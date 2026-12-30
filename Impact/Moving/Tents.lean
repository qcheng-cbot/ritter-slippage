import Impact.Moving.Weight
/-! An integral of nonnegative rank-one kernels on the unit square. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

abbrev pairs : Measure (ℝ × ℝ) := μ.prod μ
def both (p : ℝ × ℝ) := kern p + kern p.swap
def panel (p v : ℝ × ℝ) := weight v.1 * (hit v.1 v.2 p.1 * hit v.1 v.2 p.2)

theorem weight_meas : Measurable weight := measurable_id.pow_const _

theorem panel_meas : Measurable (Function.uncurry panel) :=
  (weight_meas.comp measurable_snd.fst).mul
    ((hit_meas measurable_snd.fst measurable_snd.snd measurable_fst.fst).mul
      (hit_meas measurable_snd.fst measurable_snd.snd measurable_fst.snd))

theorem panel_nn (p v : ℝ × ℝ) (hv : 0 < v.1) : 0 ≤ panel p v :=
  mul_nonneg (Real.rpow_nonneg hv.le _) (mul_nonneg (hit_nonneg _ _ _) (hit_nonneg _ _ _))

theorem kernel_eq {p : ℝ × ℝ} (hp : p.1 ≠ p.2) :
    G |p.1-p.2| = both p := by
  simp only [both,kern,Prod.fst_swap,Prod.snd_swap]
  rcases lt_or_gt_of_ne hp with h|h
  · rw [G_zero (sub_nonpos.mpr h.le),zero_add,abs_of_neg (sub_neg.mpr h),neg_sub]
  · rw [G_zero (sub_nonpos.mpr h.le),add_zero,abs_of_pos (sub_pos.mpr h)]

theorem away : ∀ᵐ p ∂pairs, p.1 ≠ p.2 := by
  apply (Measure.ae_prod_iff_ae_ae (p:=fun p : ℝ × ℝ => p.1 ≠ p.2)
    (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  filter_upwards with t
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

theorem panel_integral {p : ℝ × ℝ} (hp : p.1 ≠ p.2) :
    Integrable (panel p) boxes ∧ (∫ v, panel p v ∂boxes) = (16/5)*both p := by
  have hd : 0 < |p.1-p.2| := abs_pos.mpr (sub_ne_zero.mpr hp)
  have he (r : ℝ) : (∫ x, panel p (r,x)) = weight r * tent |p.1-p.2| r := by
    simp only [panel,integral_const_mul,(overlap r p.1 p.2).2]
  have hm : Measurable (panel p) :=
    panel_meas.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (panel p) boxes := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with r
      exact (overlap r p.1 p.2).1.const_mul (weight r)
    · apply (weighted hd).1.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [←he]
      exact integral_congr_ae (Eventually.of_forall fun x =>
        (Real.norm_of_nonneg (panel_nn p (r,x) hr)).symm)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,←kernel_eq hp]
  simp only [he]
  exact (weighted hd).2

theorem panel_ig : Integrable (Function.uncurry panel) (pairs.prod boxes) := by
  apply (integrable_prod_iff panel_meas.aestronglyMeasurable).mpr
  refine ⟨away.mono fun _ hp => (panel_integral hp).1,?_⟩
  have h : Integrable both pairs := (kern_int unit unit).add (kern_int unit unit).swap
  apply (h.const_mul (16/5)).congr
  filter_upwards [away] with p hp
  change (16/5)*both p = ∫ v, ‖panel p v‖ ∂boxes
  rw [←(panel_integral hp).2]
  have hc : ∀ᵐ v ∂boxes, 0 < v.1 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Eventually.of_forall fun _ => hr
  exact integral_congr_ae (hc.mono fun v hv => (Real.norm_of_nonneg (panel_nn p v hv)).symm)

end Impact.Moving
