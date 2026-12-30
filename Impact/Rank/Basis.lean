import Impact.Rank.Pane

/-! Outward fourth-root coordinates for the adjoint fields. -/
namespace Impact.Rank
open Gap Gap.Panels Packed

structure Basis where
  den : ℕ
  f : List ℤ
  g : List ℤ

def grid : ℕ := 10000000000

structure Gate where
  lo : ℕ
  hi : ℕ

def Gate.ok (d : Gate) (l r : ℕ) :=
  decide (d.lo < d.hi) &&
    decide (S*d.lo^4+r^4*grid^4 ≤ S*grid^4) &&
    decide (S*grid^4 ≤ S*d.hi^4+l^4*grid^4)

def series (n a : Packed) : List ℤ → Packed
  | [] => coeff 0
  | y::ys => ((a.pow (ys.length+1)).sc y).add (n.mul (series n a ys))

def runback (l r : ℕ) (n a : Packed) (x y : ℤ) :=
  (a.sc (x*(r:ℤ)^4-y*(l:ℤ)^4+(y-x)*S)).sub (n.sc ((y-x)*S))

def shapeTests (l r k e zden : ℕ) (z y : Packed) (q : List ℤ) (L R : Rail) :=
  let n := z.pow 4
  let a := y.pow 4
  let P := ((a.pow q.length).mul (y.pow e)).sc zden
  let Q := (((series n a q).mul a).mul (z.pow e)).sc
    (fieldScale*((r:ℤ)^4-(l:ℤ)^4))
  fence k (4+(4*q.length+e)) ((runback l r n a L.lo R.lo).mul P)
    Q ((runback l r n a L.hi R.hi).mul P)

def basisTest (l r k : ℕ) (z y : Packed) (q : Basis) (L R : Duo) :=
  shapeTests l r k 3 q.den z y q.f L.1 R.1 &&
  shapeTests l r k 0 q.den z y q.g L.2 R.2

def shapeList (l r k : ℕ) (z y : Packed) : List Basis → List Duo → List Duo → Bool
  | [],[],[] => true
  | q::qs, v::vs, w::ws => basisTest l r k z y q v w && shapeList l r k z y qs vs ws
  | _,_,_ => false

def pass (q : List Basis) (l r : Site) (d : Gate) :=
  let k := 3730
  d.ok l.z r.z &&
  shapeList l.z r.z k (affine k d.lo d.hi) ((both k).sc grid) q l.entry r.entry

noncomputable section

def poly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | h::hs,x => (h:ℝ)+x*poly hs x

def r4 (t : ℝ) := (1-t)^(1/4:ℝ)
def part (s : List ℤ) (e den : ℕ) (t : ℝ) := poly s (1-t)*r4 t^e/den
def Basis.F (q : Basis) := part q.f 3 q.den
def Basis.G (q : Basis) := part q.g 0 q.den

variable {k l r : ℕ} {u v x t s : ℝ} {n a : Packed}

theorem grid_pos : 0 < (grid:ℝ) := by norm_num [grid]

theorem r4_pow (t : ℝ) (ht : t ≤ 1) : r4 t ^ 4 = 1-t := by
  rw [r4,←Real.rpow_mul_natCast (sub_nonneg.mpr ht)]
  norm_num

theorem gate_range {d : Gate} (w : Window l r t) (h : d.ok l r = true) :
    d.lo < d.hi ∧ d.lo ≤ (grid:ℝ)*r4 t ∧ (grid:ℝ)*r4 t ≤ d.hi := by
  simp only [Gate.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have h1 : (S:ℝ)*d.lo^4+(r:ℝ)^4*grid^4 ≤ (S:ℝ)*grid^4 := by exact_mod_cast h.1.2
  have h2 : (S:ℝ)*grid^4 ≤ (S:ℝ)*d.hi^4+(l:ℝ)^4*grid^4 := by exact_mod_cast h.2
  have he := time_scaled l
  have hf := time_scaled r
  push_cast at he hf
  rw [←hf] at h1
  rw [←he] at h2
  have ht : t ≤ 1 := w.inside.2
  have hy : 0 ≤ r4 t := Real.rpow_nonneg (sub_nonneg.mpr ht) _
  have hg := grid_pos
  have hz : 0 ≤ (S:ℝ)*grid^4 := mul_nonneg Spos.le (by positivity)
  refine ⟨h.1.1,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
    rw [mul_pow,r4_pow t ht]
    apply le_of_mul_le_mul_left _ Spos
    linarith only [h1,mul_le_mul_of_nonneg_right w.stop hz]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  rw [mul_pow,r4_pow t ht]
  apply le_of_mul_le_mul_left _ Spos
  linarith only [h2,mul_le_mul_of_nonneg_right w.start.le hz]

theorem series_ok (hn : Holds k u v 4 n (s*x)) (ha : Holds k u v 4 a s)
    (q : List ℤ) :
    Holds k u v (4*q.length) (series n a q) (s^q.length*poly q x) := by
  induction q with
  | nil => simpa [series,poly] using Holds.cn k u v 0
  | cons y ys ih =>
    have h := ((ha.pow (ys.length+1)).sc y).add (show Holds k u v (4*(ys.length+1)) _
        (s*x*(s^ys.length*poly ys x)) by
          rw [Nat.mul_succ,add_comm]
          exact hn.mul ih)
    rw [List.length_cons,poly]
    convert h using 1
    ring

theorem runback_ok (hw : Window l r t) (hn : Holds k u v 4 n (s*(1-t)))
    (ha : Holds k u v 4 a s) (x y : ℤ) :
    Holds k u v 4 (runback l r n a x y) (span l r*arc l r t x y*s) := by
  have h := (ha.sc (x*(r:ℤ)^4-y*(l:ℤ)^4+(y-x)*S)).sub (hn.sc ((y-x)*S))
  rw [hw.arc_eq]
  convert h using 1
  unfold S
  push_cast
  ring

end
end Impact.Rank
