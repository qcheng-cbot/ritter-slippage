import Impact.Rate.TwoCuts
/-! Edge strips and an absolute bound for the bilinear form. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def stripAt (c h : ℝ) := (Icc (c-h) c).indicator (fun _ => (1:ℝ))

variable {f g : ℝ → ℝ} {c h C : ℝ} {I : Cell}

theorem strip_nn (c h t : ℝ) : 0 ≤ stripAt c h t := indicator_nonneg (fun _ _ => zero_le_one) _

theorem strip_ig (c h : ℝ) : Integrable (stripAt c h) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

theorem strip_total (c : ℝ) (hh : 0 ≤ h) :
    (∫ t, stripAt c h t) = h := by
  rw [stripAt,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,
    Real.volume_real_Icc,sub_sub_cancel,max_eq_left hh]

theorem edge_point (I : Cell) (hh : 0 ≤ h) (t d : ℝ) :
    |diff (clipTo I (fun _ => d)) h t| ≤ |d| *(stripAt I.a h t+stripAt I.b h t) := by
  have hn := abs_nonneg d
  have ht := I.lt
  simp only [diff,clipTo,Cell.dom,stripAt,indicator,mem_Ioc,mem_Icc]
  split_ifs <;> simp only [sub_zero,zero_sub,sub_self,abs_neg,abs_zero,zero_add,
    add_zero,mul_one,mul_zero,mul_add] <;> first | linarith | grind

theorem edge_mass (hi : Interior I h) (d : ℝ) :
    (∫ t, |diff (clipTo I (fun _ => d)) h t| ∂μ) ≤ |d| *(2*h) := by
  have he := hi.translated (Nice.const d)
  apply (setIntegral_le_integral he.ig.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans
  have hl : Integrable (fun t => stripAt I.a h t+stripAt I.b h t) :=
    (strip_ig _ _).add (strip_ig _ _)
  have ht := integral_mono he.ig.abs (hl.const_mul |d|) (fun t => edge_point I hi.pos.le t d)
  rw [integral_const_mul,integral_add (strip_ig _ _) (strip_ig _ _),strip_total _ hi.pos.le,
    strip_total _ hi.pos.le,←two_mul] at ht
  exact ht

theorem column_le (hf : Relax.Field C f) (hg : Nice g) :
    |form unit unit f g| ≤ C*(4/3)*(∫ t, |g t| ∂μ) := by
  have hi := (show Nice f from ⟨_,hf⟩).form_ig hg
  rw [form,integral_prod_symm _ hi,←integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae hi.integral_prod_right.abs (hg.ig.abs.const_mul _)
  filter_upwards [ae_restrict_mem unit.meas] with u hu
  apply abs_integral_le_integral_abs.trans
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (unit_col_le hu) hf.nn)
    (abs_nonneg (g u))
  apply le_trans _ hl
  rw [Cell.mass,←integral_const_mul,←integral_mul_const]
  have h1 : Integrable (fun t => integrand f g (t,u)) μ :=
    (mult_ig (G_intR unit u) ((show Nice f from ⟨_,hf⟩).mul (Nice.const (g u))))
  apply integral_mono h1.abs (((G_intR unit u).const_mul C).mul_const _)
  intro t
  simp only [integrand,kern,abs_mul,abs_of_nonneg (G_nn _)]
  rw [←mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf.bound t) (G_nn _)) (abs_nonneg _)

theorem bounded_clip (hf : Relax.Field C f) (I : Cell) : Relax.Field C (clipTo I f) := by
  refine ⟨hf.meas.indicator I.meas,fun t => ?_⟩
  unfold clipTo indicator
  split
  · exact hf.bound _
  rw [abs_zero]
  exact hf.nn

theorem diff_clip (hf : Relax.Field 512 f) (I : Cell) (h : ℝ) :
    Relax.Field 1024 (diff (clipTo I f) h) := by
  have he := bounded_clip hf I
  have hs : Relax.Field 512 (shift (clipTo I f) h) :=
    ⟨he.meas.comp (measurable_id.add measurable_const),fun _ => he.bound _⟩
  rw [show (1024:ℝ)=512+512 by norm_num]
  exact hs.sub he

end Impact.Rate

