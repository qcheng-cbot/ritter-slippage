import Impact.Clock.Cuts
/-! An integrable majorant for difference quotients in the position
of the cut, uniform even when the cut moves across the diagonal. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice
open Moving

variable {t u c d h : ℝ}

def radius (c u : ℝ) := G2 (u-c)+G2 (c-u)

theorem radius_nn (c u : ℝ) : 0 ≤ radius c u :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem radius_eq (hu : u ≠ c) : radius c u = (Real.sqrt |u-c|)⁻¹ := by
  rw [radius,G2_eq]
  have h : (-1/2:ℝ) = -(1/2:ℝ) := by norm_num
  rcases lt_or_gt_of_ne hu with hh|hh
  · rw [posPow_of_nonpos (by norm_num) (sub_nonpos.mpr hh.le),
      posPow_of_nonneg _ (sub_nonneg.mpr hh.le),zero_add,abs_sub_comm,abs_of_pos (sub_pos.mpr hh),
      h,Real.sqrt_eq_rpow,Real.rpow_neg (sub_nonneg.mpr hh.le)]
  rw [posPow_of_nonneg _ (sub_nonneg.mpr hh.le),
    posPow_of_nonpos (by norm_num) (sub_nonpos.mpr hh.le),add_zero,abs_of_pos (sub_pos.mpr hh),
    h,Real.sqrt_eq_rpow,Real.rpow_neg (sub_nonneg.mpr hh.le)]

theorem small (ht : u < t) (hu : u ≠ c) (hh : h ≠ 0) :
    |portion (c+h) (t,u)-portion c (t,u)| * G (t-u) ≤
    |h| * (third (t-u) * (2*radius c u)) := by
  have hx := sub_pos.mpr ht
  have hy := abs_pos.mpr (sub_ne_zero.mpr hu)
  by_cases hp : portion (c+h) (t,u) = portion c (t,u)
  · rw [hp,sub_self,abs_zero,zero_mul]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (third_nn _) (by have := radius_nn c u;positivity))
  have h1 : |portion (c+h) (t,u)-portion c (t,u)| * (t-u) ≤ |h| := by
    rcases le_total 0 h with h0|h0
    · rw [abs_of_nonneg h0]
      exact (rise ht (le_add_of_nonneg_right h0)).trans (by linarith)
    rw [abs_sub_comm,abs_of_nonpos h0]
    exact (rise ht (add_le_of_nonpos_right h0)).trans (by linarith)
  have h2 := centered (portion_mem (c+h) (t,u)) (portion_mem c (t,u))
  have hb := factors hx hy (abs_pos.mpr hh) h1 h2 (active ht hp)
  have he : G (t-u) = Real.sqrt (t-u) * third (t-u) := by
    rw [G,third,posPow_of_nonneg _ hx.le,posPow_of_nonneg _ hx.le,Real.sqrt_eq_rpow,
      ← Real.rpow_add hx];norm_num
  rw [he,radius_eq hu]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hy)
  have hh' : 0 < Real.sqrt |u-c| := Real.sqrt_pos.mpr hy
  rw [mul_assoc |h|,mul_assoc (third _),mul_assoc 2,inv_mul_cancel₀ hh'.ne']
  linarith only [mul_le_mul_of_nonneg_right hb (third_nn (t-u))]

def cover (c : ℝ) (p : ℝ × ℝ) := third (p.1-p.2)*(2*radius c p.2)

theorem cover_ig (c : ℝ) : Integrable (cover c) (rect unit unit) := by
  have mh : Measurable (cover c) := by
    have ht : Measurable third := (measurable_id.max measurable_const).pow_const (-3/4:ℝ)
    have hh : Measurable G2 := G_meas.pow_const (2:ℕ)
    exact (ht.comp (measurable_fst.sub measurable_snd)).mul
      (measurable_const.mul ((hh.comp (measurable_snd.sub measurable_const)).add
        (hh.comp (measurable_const.sub measurable_snd))))
  have hc : Integrable (radius c) μ := (G2_intR c).add (G2_intL c)
  unfold rect
  rw [integrable_prod_iff' mh.aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun u => (third_ig u).mul_const (2*radius c u)),?_⟩
  apply (hc.const_mul (8:ℝ)).mono' (mh.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem unit.meas] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hn : 0 ≤ 2*radius c u := mul_nonneg (by norm_num) (radius_nn _ _)
  have he (t : ℝ) : ‖cover c (t,u)‖ = third (t-u)*(2*radius c u) :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (mul_nonneg (third_nn _) hn))
  simp only [he,integral_mul_const]
  have hh := mul_le_mul_of_nonneg_right (third_bound (unit.sub hu)) hn
  unfold Cell.mass at hh
  linarith only [hh]

end Impact.Clock
