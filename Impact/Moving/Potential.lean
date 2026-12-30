import Impact.Moving.Rate
import Impact.Variation
/-! Convolution with the even kernel as the sum of the past and future
fields. The whole-line translation formula only needs zero extension. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

open Strict
variable {f g : ℝ → ℝ}

theorem mult_ig {ν : Measure ℝ} (hf : Integrable f ν) (hg : Nice g) :
    Integrable (fun t => f t * g t) ν := by
  obtain ⟨C,hg⟩ := hg
  apply (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hg.meas.aestronglyMeasurable)
  filter_upwards with t
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (g t)]
  exact mul_le_mul_of_nonneg_left (hg.bound _) (norm_nonneg _)

def even (f : ℝ → ℝ) (t : ℝ) := ∫ u, both (t,u)*f u ∂μ

theorem parts (hf : Nice f) (t : ℝ) : even f t = past f t + future f t := by
  simp only [even,both,kern,Prod.fst_swap,Prod.snd_swap,add_mul]
  exact integral_add (mult_ig (G_intL unit t) hf) (mult_ig (G_intR unit t) hf)

theorem both_nn (p : ℝ × ℝ) : 0 ≤ both p := add_nonneg (G_nn _) (G_nn _)

theorem both_integrable (t : ℝ) : Integrable (fun u => both (t,u)) μ :=
  (G_intL unit t).add (G_intR unit t)

theorem both_bound {u : ℝ} (hu : u ∈ unit.dom) :
    (∫ t, both (t,u) ∂μ) ≤ 8/3 := by
  change (∫ t, G (t-u) + G (u-t) ∂μ) ≤ _
  rw [integral_add (G_intR unit u) (G_intL unit u)]
  change unit.mass _ + unit.mass _ ≤ _
  linarith only [unit_col_le hu,unit_row_le hu]

theorem ig_pair (hf : Nice f) (hg : Nice g) :
    Integrable (fun p => both p * (f p.1 * g p.2)) pairs := by
  have h : Integrable both pairs := (kern_int unit unit).add (kern_int unit unit).swap
  exact hf.choose_spec.ig_rect hg.choose_spec unit unit h

theorem ig_even (hf : Nice f) :
    Integrable (fun p => both p * f p.2) pairs := by
  simpa only [one_mul] using ig_pair (Nice.const 1) hf

theorem energy_eq (hf : Nice f) :
    Integrable (fun t => f t*even f t) μ ∧ energy f = unit.mass (fun t => f t*even f t) := by
  have he (t) : (∫ u, both (t,u)*(f t*f u) ∂μ) = f t*even f t := by
    rw [even,←integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hi := ig_pair hf hf
  constructor
  · simpa only [he] using hi.integral_prod_left
  · rw [energy,integral_prod _ hi]
    simp only [he];rfl

theorem even_L1 (hf : Nice f) :
    Integrable (even f) μ ∧ unit.mass (fun t => |even f t|) ≤ 8/3 * unit.mass (fun t => |f t|) := by
  have hi : Integrable (even f) μ := (ig_even hf).integral_prod_left
  refine ⟨hi,?_⟩
  have hg : Nice (fun t => |f t|) := by
    obtain ⟨C,h⟩ := hf
    exact ⟨C,continuous_abs.measurable.comp h.meas,by intro t;rw [abs_abs];exact h.bound t⟩
  have hh := ig_even hg
  trans ∫ p, both p * |f p.2| ∂pairs
  · rw [integral_prod _ hh]
    apply integral_mono hi.abs hh.integral_prod_left
    intro t
    apply abs_integral_le_integral_abs.trans
    exact le_of_eq (integral_congr_ae (Eventually.of_forall fun u => by
      simp only [abs_mul,abs_of_nonneg (both_nn _)]))
  · rw [integral_prod_symm _ hh,←Cell.mass_mul]
    apply integral_mono_ae hh.integral_prod_right (hg.ig.const_mul _)
    filter_upwards [ae_restrict_mem unit.meas] with u hu
    change (∫ t, both (t,u) * |f u| ∂μ) ≤ 8/3 * |f u|
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (both_bound hu) (abs_nonneg _)

theorem nice_shift (hf : Nice f) (h : ℝ) : Nice (shift f h) := by
  obtain ⟨C,hf⟩ := hf
  exact ⟨C,hf.meas.comp (measurable_id.add measurable_const),fun _ => hf.bound _⟩

theorem Held.even_whole (hf : Held f) (t : ℝ) :
    even f t = ∫ u, both (t,u)*f u :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by rw [hf.off u hu,mul_zero]

theorem Held.commute_even (hf : Held f) {h : ℝ} (hd : Held (diff f h)) :
    even (diff f h) = diff (even f) h := by
  have hs : Held (shift f h) := by
    refine ⟨nice_shift hf.nice h,fun t ht => ?_⟩
    have he := hd.off t ht
    rw [diff,hf.off t ht,sub_zero] at he
    exact he
  ext t
  have he : even (diff f h) t = even (shift f h) t - even f t := by
    simp only [even,diff,shift,mul_sub]
    exact integral_sub (mult_ig (both_integrable t) hs.nice) (mult_ig (both_integrable t) hf.nice)
  rw [he,diff,hf.even_whole (t+h),hs.even_whole]
  congr 1
  rw [←integral_add_right_eq_self (fun u => both (t+h,u)*f u) h]
  simp [both,kern,shift]

end Impact.Moving
