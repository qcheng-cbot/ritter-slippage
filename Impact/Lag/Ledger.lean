import Impact.Lag.Digit

namespace Impact.Lag
open Cert

structure Entry where
  a : ℕ
  b : ℕ
  u : ℕ
  later : ℕ
  now : ℕ
  earlier : ℕ

namespace Entry
variable (c : Entry) (s : Scale)
def r : Rate := ⟨0,0,c.u,c.a,c.b,0,0⟩
def ok (d : ℕ) : Bool :=
  s.check (d+1) c.later && s.check d c.now && s.check (d-1) c.earlier &&
    decide (2*c.now+2 ≤ c.later+c.earlier)
def lo := c.later + c.earlier - (2*c.now + 2)
def hi := c.lo + 4
def xp := c.r.xp s
def xm := c.r.xm s
def zp := c.r.zp s
def zm := c.r.zm s
def fee := c.r.cost s
end Entry

def lowFirst (b : ℕ) (f : Entry → ℕ) : List Entry → ℕ
  | [] => 0
  | c::cs => f c + 2^b * lowFirst b f cs
def highFirst (b : ℕ) (f : Entry → ℕ) : List Entry → ℕ
  | [] => 0
  | c::cs => f c * (2^b)^cs.length + highFirst b f cs

variable (b : ℕ) (f : Entry → ℕ) (l m : List Entry)
theorem low_append : lowFirst b f (l++m) =
    lowFirst b f l + (lowFirst b f m <<< (b*l.length)) := by
  rw [Nat.shiftLeft_eq,pow_mul]
  induction l with
  | nil => simp [lowFirst]
  | cons c cs ih => simp only [List.cons_append,lowFirst,List.length_cons,ih,pow_succ]; ring
theorem high_append : highFirst b f (l++m) =
    highFirst b f m + (highFirst b f l <<< (b*m.length)) := by
  rw [Nat.shiftLeft_eq,pow_mul]
  induction l with
  | nil => simp [highFirst]
  | cons c cs ih =>
    simp only [List.cons_append,highFirst,List.length_append,ih,pow_add]
    ring

theorem low_sum : lowFirst b f l =
    ∑ i : Fin l.length, f (l.get i) * (2^b)^i.val := by
  induction l with
  | nil => simp [lowFirst]
  | cons c cs ih =>
    change _ = ∑ i : Fin (cs.length+1), f ((c::cs).get i)*(2^b)^i.val
    rw [lowFirst,ih,Fin.sum_univ_succ (n:=cs.length),Finset.mul_sum]
    simp only [List.get_eq_getElem,Fin.val_zero,List.getElem_cons_zero,pow_zero,mul_one,
      Fin.val_succ,List.getElem_cons_succ,pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem high_sum : highFirst b f l =
    ∑ i : Fin l.length, f (l.get i) * (2^b)^(l.length-1-i.val) := by
  induction l with
  | nil => simp [highFirst]
  | cons c cs ih =>
    change _ = ∑ i : Fin (cs.length+1), f ((c::cs).get i)*(2^b)^(cs.length-i.val)
    rw [highFirst,ih,Fin.sum_univ_succ (n:=cs.length)]
    simp only [List.get_eq_getElem,Fin.val_zero,List.getElem_cons_zero,Nat.sub_zero,
      Fin.val_succ,List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show cs.length-1-i.val = cs.length-(i.val+1) by omega]

def mass (g : Entry → ℕ) (L : List Entry) := (L.map g).sum
theorem mass_sum : mass f l = ∑ i, f (l.get i) := by
  conv => lhs; unfold mass; rw [← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

structure Report where
  n : ℕ
  ok : Bool
  extra : ℕ
  pos : ℕ
  neg : ℕ
  root : ℕ
  ker : ℕ
  px : ℕ
  mx : ℕ
  pz : ℕ
  mz : ℕ
  low : ℕ
  high : ℕ

def account (b : ℕ) (s : Scale) (start : ℕ) (L : List Entry) : Report :=
  ⟨L.length, (L.zipIdx start).all (fun d => d.1.ok s d.2),
    mass (·.fee s) L, mass (·.xp s) L, mass (·.xm s) L,
    mass (fun c => c.zp s + c.zm s) L, mass Entry.hi L,
    highFirst b (·.xp s) L, highFirst b (·.xm s) L,
    lowFirst b (·.zp s) L, lowFirst b (·.zm s) L,
    lowFirst b Entry.lo L, lowFirst b Entry.hi L⟩
def Report.join (b : ℕ) (u v : Report) : Report :=
  ⟨u.n+v.n,u.ok && v.ok,u.extra+v.extra,u.pos+v.pos,u.neg+v.neg,u.root+v.root,u.ker+v.ker,
    v.px+(u.px <<< (b*v.n)), v.mx+(u.mx <<< (b*v.n)),
    u.pz+(v.pz <<< (b*u.n)), u.mz+(v.mz <<< (b*u.n)),
    u.low+(v.low <<< (b*u.n)), u.high+(v.high <<< (b*u.n))⟩

theorem account_append (s : Scale) (i : ℕ) :
    account b s i (l++m) = Report.join b (account b s i l) (account b s (i+l.length) m) := by
  simp [account,Report.join,List.zipIdx_append,mass,low_append,high_append]

def single (s : Scale) (i : ℕ) (c : Entry) : Report :=
  ⟨1,c.ok s i,c.fee s,c.xp s,c.xm s,c.zp s + c.zm s,c.hi,c.xp s,c.xm s,c.zp s,c.zm s,c.lo,c.hi⟩

theorem account_one (s : Scale) (i : ℕ) (c : Entry) :
    account b s i [c] = single s i c := by
  simp [account,single,mass,highFirst,lowFirst]
end Impact.Lag
