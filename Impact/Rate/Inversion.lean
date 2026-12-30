import Impact.Rate.Sector
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! A reciprocal substitution at the critical exponent, valid
also when the integration path crosses a singularity. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def evenK (x : ℝ) := G x + G (-x)
def oddF (x : ℝ) := F x - F (-x)
def exponent (h : ℝ) := h ^ (-7/4:ℝ)
def bump (x : ℝ) := (2*oddF x - oddF (x+1) - oddF (x-1))/x
def bumpAt (r x : ℝ) := bump (|x|/r) / r

variable {a b x h : ℝ}

theorem even_inv (x : ℝ) : evenK (-x) = evenK x := by
  rw [evenK,evenK,neg_neg,add_comm]

theorem evenMeas : Measurable evenK := G_meas.add (G_meas.comp measurable_neg)

theorem even_ii (a b : ℝ) : IntervalIntegrable evenK volume a b := by
  have h : IntervalIntegrable (fun t => G (-t)) volume a b := by
    simpa only [zero_sub,neg_neg] using (G_ii (-a) (-b)).comp_sub_left 0
  exact (G_ii a b).add h

theorem even_int (a b : ℝ) :
    (∫ t in a..b, evenK t) = oddF b - oddF a := by
  have h : IntervalIntegrable (fun t => G (-t)) volume a b := by
    simpa only [zero_sub,neg_neg] using (G_ii (-a) (-b)).comp_sub_left 0
  unfold evenK oddF
  rw [intervalIntegral.integral_add (G_ii _ _) h,intervalIntegral.integral_comp_neg,
    G_int,G_int]
  ring

theorem K_scaled (hh : 0 < h) (x : ℝ) : G (h*x) = h^(-1/4:ℝ)*G x := by
  rcases le_or_gt x 0 with hx|hx
  · rw [G_zero hx,G_zero (mul_nonpos_of_nonneg_of_nonpos hh.le hx),mul_zero]
  unfold G
  rw [posPow_of_nonneg _ hx.le,posPow_of_nonneg _ (by positivity),Real.mul_rpow hh.le hx.le]

theorem exp_scaled (hh : 0 < h) (x d : ℝ) :
    exponent h * evenK (x+h*d) = (h^2)⁻¹ * evenK (x/h+d) := by
  rw [show x+h*d=h*(x/h+d) by field_simp,evenK,←mul_neg,K_scaled hh,K_scaled hh,
    ←mul_add,←evenK,exponent,←mul_assoc,←Real.rpow_add hh]
  norm_num [Real.rpow_neg hh.le,Real.rpow_two]

theorem invert (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) :
    (fun t => x/t) '' Icc a b = Icc (x/b) (x/a) := by
  have hb := ha.trans_le hab
  ext z
  constructor
  · rintro ⟨t,⟨l,r⟩,rfl⟩
    exact ⟨div_le_div_of_nonneg_left hx.le (ha.trans_le l) r,
      div_le_div_of_nonneg_left hx.le ha l⟩
  rintro ⟨l,r⟩
  have hz : 0 < z := (div_pos hx hb).trans_le l
  exact ⟨x/z,⟨(le_div_iff₀ hz).mpr (by linarith only [(le_div_iff₀ ha).mp r]),
    (div_le_iff₀ hz).mpr (by linarith only [(div_le_iff₀ hb).mp l])⟩,
    by field_simp⟩

theorem reciprocal (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) (d : ℝ) :
    (∫ h in Ioc a b, exponent h * evenK (x+h*d)) =
      (oddF (x/a+d)-oddF (x/b+d))/x := by
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => x/u) (-x/t^2) (Icc a b) t := by
    intro t ht
    have ht' := ha.trans_le ht.1
    have h := (hasDerivAt_const (𝕜:=ℝ) t x).div (hasDerivAt_id' t) ht'.ne'
    convert h.hasDerivWithinAt using 1
    ring
  have hj : InjOn (fun u => x/u) (Icc a b) := by
    intro t ht u hu he
    have ht' := ha.trans_le ht.1
    have hu' := ha.trans_le hu.1
    dsimp at he
    field_simp at he
    exact he.symm
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hj
    (fun t => evenK (t+d))
  rw [invert ha hab hx,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (div_le_div_of_nonneg_left hx.le ha hab),
    intervalIntegral.integral_comp_add_right,even_int] at he
  rw [he,←MeasureTheory.integral_div]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have ht' := ha.trans ht.1
  dsimp only
  rw [exp_scaled ht',smul_eq_mul,neg_div,abs_neg,abs_of_pos (by positivity)]
  field_simp

end Impact.Rate
