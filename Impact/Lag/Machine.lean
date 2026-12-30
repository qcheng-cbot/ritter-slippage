import Impact.Lag.Ledger

namespace Impact.Lag
open Cert

def Report.agree (b : ℕ) (v : Report) :=
  read b v.n v.px v.pz v.high + read b v.n v.mx v.mz v.high
def Report.cross (b : ℕ) (v : Report) :=
  read b v.n v.px v.mz v.low + read b v.n v.mx v.pz v.low
def Report.good (b : ℕ) (s : Scale) (p q : ℕ) (v : Report) : Bool :=
  (v.n == s.T) && v.ok && (v.pos == v.neg) &&
    decide ((v.pos+v.neg)*v.root*v.ker < 2^b) && decide (0 < q) &&
    decide (2*(s.T*s.M*s.R^4) ≤ 5*v.extra) &&
    decide (q*s.T*s.R*v.agree b + p*s.H*s.M*v.extra < q*s.T*s.R*v.cross b)

/- The literal format is deliberately immaterial to soundness.
Each word contains two 32-bit values and four 96-bit values. -/
def decode (x : ℕ) : Entry :=
  ⟨x%2^32,(x >>> 32)%2^32,(x >>> 64)%2^96,
    (x >>> 160)%2^96,(x >>> 256)%2^96,(x >>> 352)%2^96⟩

def half (d : ℕ) := 448 * 2^d
def items : ℕ → ℕ → List Entry
  | 0,x => [decode x]
  | d+1,x => items d (x % 2^(half d)) ++ items d (x >>> half d)

def run (b : ℕ) (s : Scale) : ℕ → ℕ → ℕ → Report
  | 0,x,i => single s i (decode x)
  | d+1,x,i => Report.join b (run b s d (x % 2^(half d)) i)
    (run b s d (x >>> half d) (i+2^d))

theorem items_length (d x : ℕ) : (items d x).length = 2^d := by
  induction d generalizing x with
  | zero => simp [items]
  | succ d ih => rw [items,List.length_append,ih,ih,pow_succ,mul_two]

theorem run_eq (b : ℕ) (s : Scale) (d x i : ℕ) :
    run b s d x i = account b s i (items d x) := by
  induction d generalizing x i with
  | zero => rw [items,run,account_one]
  | succ d ih => rw [items,account_append,items_length,run,ih,ih]

inductive Data
  | chunk : ℕ → ℕ → Data
  | link : Data → Data → Data

namespace Data
def entries : Data → List Entry
  | .chunk d x => items d x
  | .link u v => u.entries ++ v.entries

def process (b : ℕ) (s : Scale) : Data → ℕ → Report
  | .chunk d x,i => run b s d x i
  | .link u v,i =>
    let a := u.process b s i
    Report.join b a (v.process b s (i+a.n))

theorem process_eq (b : ℕ) (s : Scale) (l : Data) (i : ℕ) :
    l.process b s i = account b s i l.entries := by
  induction l generalizing i with
  | chunk d x => exact run_eq b s d x i
  | link u v hu hv => rw [process,entries,account_append,hu];simp only [hv];rfl

def test (b : ℕ) (s : Scale) (p q : ℕ) (l : Data) :=
  (l.process b s 0).good b s p q

end Data
end Impact.Lag
