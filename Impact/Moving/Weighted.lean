import Impact.Moving.Reflect
/-! At a frozen crossing we can use a sharper, distance-weighted kernel estimate. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

open Strict

def third (x : ℝ) := posPow (-3/4) x
variable {w t x y d h : ℝ}

theorem third_nn (x : ℝ) : 0 ≤ third x := Real.rpow_nonneg (le_max_right _ _) _

theorem third_ig (w : ℝ) : Integrable (fun u => third (u-w)) μ := by
  have hi := (posPow_ii (by norm_num : (-1:ℝ)< -3/4)
    (by norm_num) (0-w) (1-w)).comp_sub_right w
  rw [sub_add_cancel,sub_add_cancel] at hi
  exact hi.1

theorem third_bound (hw : w ∈ Icc (0:ℝ) 1) :
    unit.mass (fun u => third (u-w)) ≤ 4 := by
  unfold third
  rw [Cell.mass_eq,intervalIntegral.integral_comp_sub_right,
    posPow_int (by norm_num) (by norm_num),show (-3/4:ℝ)+1=1/4 by norm_num]
  change (posPow _ (1-w)-posPow _ (0-w)) / _ ≤ _
  rw [posPow_of_nonpos (by norm_num) (sub_nonpos.mpr hw.1),sub_zero,
    posPow_of_nonneg _ (sub_nonneg.mpr hw.2)]
  have hu := Real.rpow_le_one (sub_nonneg.mpr hw.2) (sub_le_self _ hw.1)
    (by norm_num : (0:ℝ) ≤ 1/4)
  linarith only [hu]

theorem product_G (hx : 0 < x) : G x*x = x^(3/4:ℝ) := by
  rw [G,posPow_of_nonneg _ hx.le,←Real.rpow_add_one hx.ne']
  norm_num

theorem weighted_pos (hx : 0 < x) (hh : 0 ≤ h) :
    |G (x+h)-G x| * Real.sqrt x ≤ h * third x := by
  have hd := G_anti hx (le_add_of_nonneg_right hh)
  have he : (G x-G (x+h))*x ≤ h*G x := by
    have hu : G x*x ≤ G (x+h)*(x+h) := by
      rw [product_G hx,product_G (by positivity)]
      exact Real.rpow_le_rpow hx.le (le_add_of_nonneg_right hh) (by norm_num)
    linarith only [hu,mul_le_mul_of_nonneg_left hd hh]
  have ht : G x*Real.sqrt x = third x*x := by
    rw [G,third,posPow_of_nonneg _ hx.le,posPow_of_nonneg _ hx.le,
      Real.sqrt_eq_rpow,←Real.rpow_add hx,←Real.rpow_add_one hx.ne']
    norm_num
  rw [abs_of_nonpos (sub_nonpos.mpr hd)]
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg x),
    congrArg (fun a => h*a) ht]

theorem weighted_all (x : ℝ) (hh : 0 ≤ h) :
    |G (x+h)-G x| * (Real.sqrt |x|+Real.sqrt h) ≤
    h*third x + (2*Real.sqrt h)*|G (x+h)-G x| := by
  have hn := mul_nonneg (Real.sqrt_nonneg h) (abs_nonneg (G (x+h)-G x))
  rcases lt_or_ge 0 x with hx|hx
  · rw [abs_of_pos hx];linarith only [hn,weighted_pos hx hh]
  have hu := mul_nonneg hh (third_nn x)
  by_cases hk : x+h ≤ 0
  · rw [G_zero hk,G_zero hx,sub_zero,abs_zero,zero_mul,mul_zero,add_zero]
    exact hu
  have hl : |x| ≤ h := by rw [abs_of_nonpos hx];linarith
  linarith only [hu,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl) (abs_nonneg (G (x+h)-G x))]

theorem weighted_pair (h : t ≤ w) (u : ℝ) :
    |G (u-t)-G (u-w)| * (Real.sqrt |u-w|+Real.sqrt (w-t)) ≤
    (w-t)*third (u-w) + (2*Real.sqrt (w-t))*|G (u-t)-G (u-w)| := by
  simpa only [show u-w+(w-t)=u-t by ring] using weighted_all (u-w) (sub_nonneg.mpr h)

theorem weighted_integral (ht : 0 ≤ t) (h : t ≤ w) (hw : w ≤ 1) :
    unit.mass (fun u => (w-t)*third (u-w) + (2*Real.sqrt (w-t))*|G (u-t)-G (u-w)|)
      ≤ 10*(w-t) := by
  have hh := sub_nonneg.mpr h
  have hi : Integrable (fun u => |G (u-t)-G (u-w)|) μ := ((G_intR _ _).sub (G_intR _ _)).abs
  have he := mul_le_mul_of_nonneg_left ((diff_kernel ht h hw).trans
    (simple_bound hh (by linarith))) (Real.sqrt_nonneg (w-t))
  have hu := mul_le_mul_of_nonneg_left (third_bound ⟨ht.trans h,hw⟩) hh
  unfold Cell.mass at *
  rw [integral_add ((third_ig w).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul]
  linarith only [he,hu,Real.sq_sqrt hh]

theorem F_far (hd : 0 < d) (hx : d ≤ x) (h : x ≤ y) :
    F y - F x ≤ (y-x)*G d := by
  rw [←G_int]
  have hi := intervalIntegral.integral_mono_on h (G_ii x y)
    (intervalIntegrable_const (c:=G d)) (fun _ hu => G_anti hd (hx.trans hu.1))
  rwa [intervalIntegral.integral_const,smul_eq_mul] at hi

end Impact.Moving
