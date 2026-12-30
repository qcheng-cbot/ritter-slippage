import Impact.Rate.Form
/-! An L¹ bound on the convolution kernel yields an L² bound on the form. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {K f : ℝ → ℝ} {h : ℝ}

theorem row_le (hi : Integrable K) (t : ℝ) :
    (∫ u, |K (t-u)| ∂μ) ≤ ∫ x, |K x| := by
  have he := integral_sub_left_eq_self (fun x => |K x|) volume t
  exact (setIntegral_le_integral (hi.abs.comp_sub_left t)
    (Eventually.of_forall fun _ => abs_nonneg _)).trans_eq he

theorem diff_ig (hm : Measurable K) (hi : Integrable K) :
    Integrable (fun p => K (p.1-p.2)) pairs := by
  apply (integrable_prod_iff (hm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun t => (hi.comp_sub_left t).integrableOn,?_⟩
  apply ((Nice.const (∫ x, |K x|)).ig).mono'
    ((hm.comp
      ((@measurable_fst ℝ ℝ _ _).sub measurable_snd)).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  filter_upwards with t
  simp only [Function.comp_apply,Real.norm_eq_abs]
  rw [abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  exact row_le hi _

def firstSq (K f : ℝ → ℝ) (p : ℝ × ℝ) := |K (p.1-p.2)| * f p.1 ^ 2

theorem first_ig (hm : Measurable K) (hi : Integrable K) (hf : Nice f) :
    Integrable (firstSq K f) pairs := by
  simpa only [firstSq,mul_one] using
    (hf.power 2).choose_spec.ig_rect (Nice.const 1).choose_spec unit unit (diff_ig hm hi).abs

theorem sq_eq (hf : Held f) : Moving.sq f = ∫ t, f t ^ 2 ∂μ := by
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    by rw [hf.off t ht];norm_num

theorem first_le (hm : Measurable K) (hi : Integrable K) (hf : Held f) :
    (∫ p, firstSq K f p ∂pairs) ≤ (∫ x, |K x|) * Moving.sq f := by
  have hh := first_ig hm hi hf.nice
  rw [integral_prod _ hh,sq_eq hf,←integral_const_mul]
  apply integral_mono hh.integral_prod_left ((hf.nice.power 2).ig.const_mul _)
  intro t
  simp only [firstSq,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (row_le hi t) (sq_nonneg _)

theorem young (hm : Measurable K) (hi : Integrable K) (he : ∀ t, K (-t)=K t) (hf : Held f) :
    Integrable (quad K f) pairs ∧
      |∫ p, quad K f p ∂pairs| ≤ (∫ x, |K x|)*Moving.sq f := by
  have hq : Integrable (quad K f) pairs :=
    hf.nice.choose_spec.ig_rect hf.nice.choose_spec _ _ (diff_ig hm hi)
  have hh := first_ig hm hi hf.nice
  have hj : Integrable (fun p => firstSq K f p.swap) pairs := hh.swap
  have hh' : 2*(∫ p, |quad K f p| ∂pairs) ≤ 2*(∫ p, firstSq K f p ∂pairs) := by
    have hs : (∫ p, firstSq K f p ∂pairs) + (∫ p, firstSq K f p.swap ∂pairs) =
        2*(∫ p, firstSq K f p ∂pairs) := by rw [integral_prod_swap,two_mul]
    rw [←integral_const_mul,←hs,←integral_add hh hj]
    apply integral_mono (hq.abs.const_mul _) (hh.add hj)
    intro p
    simp only [quad,firstSq,Pi.add_apply,Prod.fst_swap,Prod.snd_swap,abs_mul]
    rw [show p.2-p.1=-(p.1-p.2) by ring,he,←mul_add,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith only [sq_nonneg (|f p.1|-|f p.2|),sq_abs (f p.1),sq_abs (f p.2)]
  exact ⟨hq,abs_integral_le_integral_abs.trans
    (by linarith only [hh',first_le hm hi hf])⟩

theorem young_bump (hh : 0 < h) (hf : Held f) :
    Integrable (quad (bumpAt h) f) pairs ∧
      |∫ p, quad (bumpAt h) f p ∂pairs| ≤ total*Moving.sq f := by
  have hm : Measurable (bumpAt h) :=
    (bump_meas.comp (continuous_abs.measurable.div_const h)).div_const _
  rw [←(bumpAt_int hh).2]
  exact young hm (bumpAt_int hh).1 (fun _ => by rw [bumpAt,bumpAt,abs_neg]) hf

end Impact.Rate

