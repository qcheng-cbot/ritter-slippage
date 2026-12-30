import Impact.Gap.Poly
import Impact.Gap.Mean
/-!
Validating the affine enclosures used in each polynomial check.
A tangent bound follows by factoring a quartic. Two endpoint checks
suffice for a lower support by interpolation against a tangent.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def pow34 (x : ℝ) := x^(3/4:ℝ)
def fourth (x : ℝ) := x^(1/4:ℝ)

theorem root4 {x : ℝ} (hx : 0 ≤ x) : fourth x ^ 4 = x := by
  rw [fourth, ←Real.rpow_mul_natCast hx,show (1/4:ℝ)*↑(4:ℕ)=1 by norm_num,Real.rpow_one]

theorem root3 {x : ℝ} (hx : 0 ≤ x) : fourth x ^ 3 = pow34 x := by
  rw [fourth,←Real.rpow_mul_natCast hx,show (1/4:ℝ)*↑(3:ℕ)=3/4 by norm_num];rfl

theorem pow34_four {x : ℝ} (hx : 0 ≤ x) : pow34 x ^ 4 = x^3 := by
  rw [←root3 hx,←pow_mul,mul_comm (3:ℕ) 4,pow_mul,root4 hx]

theorem pow34_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ pow34 x := Real.rpow_nonneg hx _
theorem pow34_pos {x : ℝ} (hx : 0 < x) : 0 < pow34 x := Real.rpow_pos_of_pos hx _
theorem pow34_mul {x : ℝ} (hx : 0 < x) : pow34 x * ell x = 1 := by
  rw [pow34,ell,←Real.rpow_add hx,show (3:ℝ)/4 + -3/4 = 0 by norm_num,Real.rpow_zero]

theorem tangent (r : ℝ) {x : ℝ} (hx : 0 ≤ x) : 4*r*pow34 x ≤ r^4 + 3*x := by
  set z := fourth x
  have he : 0 ≤ (r-z)^2*((r+z)^2+2*z^2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  have h1 : z^4 = x := root4 hx
  have h2 : z^3 = pow34 x := root3 hx
  rw [←h2]
  linarith only [he,h1]

theorem support {x A C Y : ℝ} (hx : 0 ≤ x) (_hy : 0 < Y) (hc : 0 < C)
    (h : 27*Y^4 ≤ 256*A*C^3) : Y*pow34 x ≤ A+C*x := by
  have ht := mul_le_mul_of_nonneg_left (tangent (3*Y/(4*C)) hx) (pow_nonneg hc.le 4)
  field_simp at ht
  apply le_of_mul_le_mul_left _ (pow_pos hc 3)
  linarith only [ht,h]

theorem interpolate {a b t u v : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (hl : u+v*a ≤ 0) (hr : u+v*b ≤ 0) : u+v*t ≤ 0 := by
  rcases le_total 0 v with hv|hv
  · linarith only [hr,mul_le_mul_of_nonneg_left hb hv]
  · linarith only [hl,mul_le_mul_of_nonpos_left ha hv]

theorem chord {a b t A C Y : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hy : 0 < Y)
    (hl : A+C*a ≤ Y*pow34 a) (hr : A+C*b ≤ Y*pow34 b) : A+C*t ≤ Y*pow34 t := by
  rcases hat.eq_or_lt with h|h
  · rwa [←h]
  let r := fourth t
  have ht := ha.trans_lt h
  have hp : 0 < r := Real.rpow_pos_of_pos ht _
  have hb := ht.le.trans htb
  have H (x : ℝ) (hx : 0 ≤ x) (hs : A+C*x ≤ Y*pow34 x) :
      (4*r*A-Y*t) + (4*r*C-3*Y)*x ≤ 0 := by
    have hh := tangent r hx
    rw [show r^4 = t from root4 ht.le] at hh
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*r by positivity),
      mul_le_mul_of_nonneg_left hh hy.le]
  have hh := interpolate hat htb (H a ha hl) (H b hb hr)
  have he : r*pow34 t = t := by
    rw [←root3 ht.le]
    exact (show r * fourth t ^ 3 = fourth t ^ 4 by unfold r; ring).trans (root4 ht.le)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,congrArg (fun z => Y*z) he]

structure Line where
  a : ℕ
  b : ℕ

namespace Line

def ev (v : Line) (t : ℝ) : ℝ := v.a + v.b*t

def lower (v : Line) (S Y l r : ℕ) :=
  decide ((v.a+v.b*l)^4*S^3 ≤ Y^4*l^3) &&
  decide ((v.a+v.b*r)^4*S^3 ≤ Y^4*r^3)

def upper (v : Line) (S Y : ℕ) :=
  decide (0 < v.b) && decide (27*Y^4 ≤ 256*v.a*(v.b*S)^3)

variable {v : Line} {S Y l r : ℕ} {x : ℝ}

theorem corner (hs : (0:ℝ) < S) (hy : (0:ℝ) < Y) (t : ℕ)
    (h : (v.a+v.b*t)^4*S^3 ≤ Y^4*t^3) :
    (v.a:ℝ) + (v.b*S:ℝ)*(t/(S:ℝ)) ≤ (Y:ℝ)*pow34 (t/(S:ℝ)) := by
  rw [mul_assoc,mul_div_cancel₀ _ hs.ne']
  have hn := pow34_nn (show (0:ℝ) ≤ t/(S:ℝ) by positivity)
  refine le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity) ?_
  rw [mul_pow,pow34_four (by positivity),div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem lower_sound (hs : (0:ℝ) < S) (hy : (0:ℝ) < Y)
    (h : v.lower S Y l r = true) (hl : (l:ℝ) ≤ S*x) (hr : (S:ℝ)*x ≤ r) :
    v.ev (S*x) ≤ (Y:ℝ)*pow34 x := by
  simp only [lower,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [ev,←mul_assoc]
  exact chord (by positivity) ((div_le_iff₀' hs).mpr hl)
    ((le_div_iff₀' hs).mpr hr) hy (corner hs hy l h.1) (corner hs hy r h.2)

theorem upper_sound (hs : (0:ℝ) < S) (hy : (0:ℝ) < Y)
    (h : v.upper S Y = true) (hx : 0 ≤ x) :
    (Y:ℝ)*pow34 x ≤ v.ev (S*x) := by
  simp only [upper,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [ev,←mul_assoc]
  exact support hx hy (mul_pos (by exact_mod_cast h.1) hs) (by exact_mod_cast h.2)

end Line
end Impact.Gap
