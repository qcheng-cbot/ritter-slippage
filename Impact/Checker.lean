import Impact.Bounds
import Impact.Mixture
/-!
The verification algorithm uses natural numbers throughout.
The root witnesses and both claimed row totals are untrusted.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Cert
namespace Rate
variable (i : Rate) (s : Scale)

def f := min i.u s.M
def g := s.M - i.f s
def xp := i.f s * i.a^2
def xm := i.g s * i.b^2
def zp := i.f s * i.a
def zm := i.g s * i.b
def cost := i.f s * i.a^4 + i.g s * i.b^4 + s.R^2 * (i.xp s + i.xm s)
def dur := i.r - i.l
def pos := i.dur * i.xp s
def neg := i.dur * i.xm s
def total := i.dur * i.cost s

def X := (i.xp s : ℝ) - i.xm s
def Z := (i.zp s : ℝ) - i.zm s

def mix : Mix where
  buy := ⟨(i.f s:ℝ)/s.M,(i.a:ℝ)/s.R,by positivity,by positivity⟩
  sell := ⟨(i.g s:ℝ)/s.M,(i.b:ℝ)/s.R,by positivity,by positivity⟩
  space := by
    dsimp only
    rw [← add_div,div_le_iff₀ s.Mpos,one_mul]
    exact_mod_cast le_of_eq (Nat.add_sub_of_le (min_le_right i.u s.M))

theorem mix_X : (s.M:ℝ) * s.R^2 * (i.mix s).x = i.X s := by
  have hm := s.Mpos
  have hr := s.Rpos
  simp only [mix,Mix.x,Side.p,X,xp,xm]
  push_cast
  field_simp

theorem mix_Z : (s.M:ℝ) * s.R * (i.mix s).z = i.Z s := by
  have hm := s.Mpos
  have hr := s.Rpos
  simp only [mix,Mix.z,Side.q,Z,zp,zm]
  push_cast
  field_simp

theorem mix_cost : (s.M:ℝ) * s.R^4 * (i.mix s).cost = i.cost s := by
  have hm := s.Mpos
  have hr := s.Rpos
  simp only [mix,Mix.cost,Mix.a,Mix.b,Side.e,Side.p,cost,xp,xm]
  push_cast
  field_simp
end Rate

def same (s : Scale) (i j : Rate) := i.xp s * j.zp s + i.xm s * j.zm s
def opp (s : Scale) (i j : Rate) := i.xp s * j.zm s + i.xm s * j.zp s
def high (s : Scale) (i j : Rate) (q : Box) :=
    (q.a+q.d+2) * same s i j + (q.b+q.c+2) * opp s i j
def low (s : Scale) (i j : Rate) (q : Box) :=
    (q.b+q.c) * same s i j + (q.a+q.d) * opp s i j
def charge (s : Scale) (i j : Rate) := weight s i j * i.X s * j.Z s

theorem pair_valid {s : Scale} {i j : Rate} {q : Box} (h : q.ok s i j = true) :
    charge s i j ≤ (high s i j q:ℝ) - low s i j q := by
  have he : i.X s * j.Z s = (same s i j:ℝ) - opp s i j := by
    simp only [Rate.X, Rate.Z,same,opp]
    push_cast
    ring
  have hu := mul_le_mul_of_nonneg_right (Box.limits h).2 (Nat.cast_nonneg (same s i j))
  have hl := mul_le_mul_of_nonneg_right (Box.limits h).1 (Nat.cast_nonneg (opp s i j))
  rw [charge,mul_assoc,he,high,low]
  push_cast
  linarith only [hu,hl]

def dot (s : Scale) (i : Rate) : List Rate → List Box → ℕ → ℕ → Bool
  | [], _, a, b => decide (i.minus + a ≤ i.plus + b)
  | _::_, [], _, _ => false
  | j::js, q::qs, a,b => q.ok s i j &&
      dot s i js qs (a + high s i j q) (b + low s i j q)

theorem dot_valid (s : Scale) (i : Rate) (L : List Rate) (qs : List Box) (a b : ℕ)
    (h : dot s i L qs a b = true) :
    (L.map (charge s i)).sum + (a:ℝ) - b ≤ (i.plus:ℝ) - i.minus := by
  induction L generalizing qs a b with
  | nil =>
    simp only [dot,decide_eq_true_eq] at h
    simp only [List.map_nil,List.sum_nil]
    have he : (i.minus:ℝ) + a ≤ i.plus + (b:ℝ) := by exact_mod_cast h
    linarith
  | cons j js ih =>
    cases qs with
    | nil => simp [dot] at h
    | cons q qs =>
      simp only [dot,Bool.and_eq_true] at h
      have hh := ih _ _ _ h.2
      push_cast at hh
      rw [List.map_cons,List.sum_cons]
      linarith only [hh,pair_valid h.1]

def rows (s : Scale) (L : List Rate) : List Rate → List (List Box) → Bool
  | [], _ => true
  | _::_, [] => false
  | i::is, q::qs => dot s i L q 0 0 && rows s L is qs

theorem rows_valid (s : Scale) (L I : List Rate) (qs : List (List Box))
    (h : rows s L I qs = true) (i : Rate) (hi : i ∈ I) :
    (L.map (charge s i)).sum ≤ (i.plus:ℝ) - i.minus := by
  induction I generalizing qs with
  | nil => simp at hi
  | cons j js ih =>
    cases qs with
    | nil => simp [rows] at h
    | cons q qs =>
      simp only [rows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hi with rfl|hm
      · simpa using dot_valid _ _ _ _ _ _ h.1
      · exact ih _ h.2 hm

def sequence (s : Scale) : ℕ → List Rate → Bool
  | t, [] => t == s.T
  | t, i::is => (i.l == t) && decide (i.l < i.r) && sequence s i.r is

def verify (s : Scale) (L : List Rate) (a b : ℕ) (qs : List (List Box)) : Bool :=
    sequence s 0 L && decide (0 < b) &&
    ((L.map (fun i => i.pos s)).sum == (L.map (fun i => i.neg s)).sum) &&
    decide (b * s.T * s.R * (L.map Rate.plus).sum +
      a * s.H * s.M * (L.map (fun i => i.total s)).sum < b * s.T * s.R * (L.map Rate.minus).sum)
      && rows s L L qs

end Cert
end Impact
