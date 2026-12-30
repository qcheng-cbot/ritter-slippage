import Impact.Rate.Schur
/-! Local integrability for the triple integral. The estimate below is
only used to justify Fubini on each compact band away from zero. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {a b : ℝ}
abbrev band (a b : ℝ) := volume.restrict (Ioc a b)
abbrev domain (a b : ℝ) := pairs.prod (band a b)

set_option maxHeartbeats 600000 in
theorem swept {X : ℝ × ℝ → ℝ} (hX : Continuous X) (hab : a ≤ b) :
    Integrable (fun v => evenK (X v.1+v.2)) (domain a b) := by
  have hm : Measurable (fun v : (ℝ × ℝ) × ℝ => evenK (X v.1+v.2)) :=
    evenMeas.comp ((hX.measurable.comp measurable_fst).add measurable_snd)
  have hi (x : ℝ) : IntervalIntegrable (fun h => evenK (x+h)) volume a b := by
    simpa only [add_sub_cancel_left] using (even_ii (x+a) (x+b)).comp_add_left x
  have he (x : ℝ) : (∫ h, ‖evenK (x+h)‖ ∂band a b) =
      oddF (x+b)-oddF (x+a) := by
    have hn (y : ℝ) : 0 ≤ evenK y := add_nonneg (G_nn _) (G_nn _)
    simp only [band,Real.norm_eq_abs,abs_of_nonneg (hn _)]
    rw [←intervalIntegral.integral_of_le hab,intervalIntegral.integral_comp_add_left,even_int]
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun p => (hi (X p)).1,?_⟩
  simp only [he]
  have h := odd_primitive
  have hc : Continuous (fun p => oddF (X p+b)-oddF (X p+a)) := by fun_prop
  have ht := rect_mul unit unit (rect_const unit unit 1) hc
  simp only [one_mul] at ht
  exact ht

theorem gap_domain (hab : a ≤ b) :
    Integrable (fun v => gapK v.2 (v.1.1-v.1.2)) (domain a b) := by
  have he (x h : ℝ) : evenK (x-h) = evenK (-x+h) := by
    rw [show -x+h=-(x-h) by ring,even_inv]
  have hh : Integrable both pairs := (kern_int unit unit).add (kern_int unit unit).swap
  have hc : Integrable (fun _ => (1:ℝ)) (band a b) := by
    exact integrableOn_const measure_Ioc_lt_top.ne
  have ht : Integrable (fun v => evenK (v.1.1-v.1.2)) (domain a b) := by
    simpa only [←sl_zero,sl,add_zero,mul_one] using hh.mul_prod hc
  simp only [gapK,fun (p : ℝ × ℝ) (r : ℝ) => he (p.1-p.2) r]
  exact ((ht.const_mul 2).sub (swept (continuous_fst.sub continuous_snd) hab)).sub
    (swept (continuous_fst.sub continuous_snd).neg hab)

def action (f : ℝ → ℝ) (p : ℝ × ℝ) (h : ℝ) :=
  exponent h * quad (gapK h) f p

theorem action_ig {f : ℝ → ℝ} (hf : Nice f) (ha : 0 < a) (hab : a ≤ b) :
    Integrable (Function.uncurry (action f)) (domain a b) := by
  obtain ⟨C,hf⟩ := hf
  have hm : Measurable (Function.uncurry (action f)) :=
    (measurable_snd.pow_const _).mul
      ((gap_meas.comp (measurable_snd.prodMk (measurable_fst.fst.sub measurable_fst.snd))).mul
        ((hf.meas.comp measurable_fst.fst).mul (hf.meas.comp measurable_fst.snd)))
  obtain ⟨L,hL⟩ := isCompact_uIcc.exists_bound_of_continuousOn (exp_cont ha hab)
  apply (((gap_domain hab).norm.mul_const (C*C)).const_mul L).mono' hm.aestronglyMeasurable
  have hs : ∀ᵐ v ∂domain a b, v.2 ∈ Ioc a b := by
    rw [Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)]
    exact Eventually.of_forall (fun _ => ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hs] with v hv
  obtain ⟨p,h⟩ := v
  simp only [Function.uncurry_apply_pair,action,quad,norm_mul,Real.norm_eq_abs]
  have he := hL h (by rw [uIcc_of_le hab];exact Ioc_subset_Icc_self hv)
  rw [Real.norm_eq_abs] at he
  exact mul_le_mul he (mul_le_mul_of_nonneg_left (mul_le_mul (hf.bound _) (hf.bound _)
    (abs_nonneg _) hf.nn) (abs_nonneg _)) (by positivity) ((abs_nonneg _).trans he)

end Impact.Rate

