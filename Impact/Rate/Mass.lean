import Impact.Rate.Test
/-! Absolute volume equals the integral of the unsigned moving average. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {v : ℝ → ℝ} {r t C : ℝ} {I : Cell}

def copies (v : ℝ → ℝ) (r t x : ℝ) := hit r x t * |v t|
def mag (v : ℝ → ℝ) (t : ℝ) := |v t|

theorem width_hit (hr : 0 ≤ r) (t : ℝ) :
    Integrable (fun x => hit r x t) ∧ (∫ x, hit r x t) = r := by
  have he : (fun x => hit r x t) = (Ico (t-r) t).indicator (fun _ => (1:ℝ)) := by
    ext x
    simp only [hit,indicator,mem_Ioc,mem_Ico,sub_le_iff_le_add,and_comm]
  rw [he]
  refine ⟨(integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico,?_⟩
  rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ico,
    sub_sub_cancel,max_eq_left hr]

theorem mag_held (hv : Held v) : Held (mag v) := by
  obtain ⟨C,hv'⟩ := hv.nice
  exact ⟨⟨C,continuous_abs.measurable.comp hv'.meas,fun t => by rw [mag,abs_abs];exact hv'.bound _⟩,
    fun t ht => by rw [mag,hv.off t ht,abs_zero]⟩

theorem volume_check (hv : Held v) (hr : 0 < r) :
    Integrable (avg (mag v) r) ∧ (∫ x, avg (mag v) r x) = unit.mass (mag v) := by
  have he (t : ℝ) : (∫ x, copies v r t x) = r*|v t| := by
    simp only [copies,integral_mul_const,(width_hit hr.le t).2]
  have hj (x : ℝ) : (∫ t, copies v r t x ∂μ) = box (mag v) r x := (mag_held hv).box_eq r x
  have hm : Measurable (Function.uncurry (copies v r)) :=
    (hit_meas measurable_const measurable_snd measurable_fst).mul
      ((mag_held hv).nice.meas.comp measurable_fst)
  have hi : Integrable (Function.uncurry (copies v r)) (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun t => (width_hit hr.le t).1.mul_const |v t|),?_⟩
    apply (hv.nice.ig.abs.const_mul r).congr
    filter_upwards with t
    change r*|v t| = ∫ x, ‖copies v r t x‖
    rw [←he]
    exact integral_congr_ae (Eventually.of_forall (fun x =>
      (Real.norm_of_nonneg (mul_nonneg (hit_nonneg _ _ _) (abs_nonneg _))).symm))
  have ht : Integrable (box (mag v) r) := by
    simpa only [Function.uncurry_apply_pair,hj] using hi.integral_prod_right
  refine ⟨ht.div_const _,?_⟩
  have hh := integral_integral_swap hi
  change (∫ t, ∫ x, copies v r t x ∂volume ∂μ) = (∫ x, ∫ t, copies v r t x ∂μ) at hh
  simp only [he,hj,integral_const_mul] at hh
  rw [show avg (mag v) r = fun x => box (mag v) r x / r by rfl,integral_div,
    ←hh,mul_div_cancel_left₀ _ hr.ne']
  rfl

theorem volume_clip (hi : I.dom ⊆ unit.dom) (v : ℝ → ℝ) :
    unit.mass (mag (clipTo I v)) = I.mass (mag v) := by
  have he : mag (clipTo I v) = clipTo I (mag v) := by
    ext t
    simp only [mag,clipTo,indicator]
    split <;> simp
  rw [he,Cell.mass,clipTo,setIntegral_indicator I.meas,inter_eq_right.mpr hi]
  rfl

theorem avg_cap (hv : Relax.Field C v) (hr : 0 < r) (t : ℝ) :
    avg (mag v) r t ≤ C := by
  have hi : IntervalIntegrable (mag v) volume t (t+r) :=
    (show Nice (mag v) from ⟨C,continuous_abs.measurable.comp hv.meas,
      fun x => by rw [mag,abs_abs];exact hv.bound _⟩).ii _ _
  have ht := intervalIntegral.integral_mono_on (g:=fun _ => C)
    (le_add_of_nonneg_right hr.le) hi intervalIntegrable_const (fun x _ => hv.bound x)
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at ht
  rw [avg,box_int hr.le,div_le_iff₀ hr,mul_comm]
  exact ht

end Impact.Rate

