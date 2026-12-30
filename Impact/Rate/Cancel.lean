import Impact.Rate.Haar
/-! Logarithmic integration and exact cancellation of the interior scales. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {a b h L U : ℝ} {f : ℝ → ℝ}

theorem dyad_ig (hf : Held f) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (dyad f) volume a b := by
  have hi : IntervalIntegrable (density f) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hf.transfer.1.mono_measure
      (Measure.restrict_mono_set _ (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)))
  have hc : ContinuousOn (fun x : ℝ => x^(-3/4:ℝ)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.rpow_const (fun t ht => Or.inl (ha.trans_le ht.1).ne')
  apply IntervalIntegrable.congr _ (hi.continuousOn_mul hc)
  rw [uIoc_of_le hab]
  intro x hx
  have hp := ha.trans hx.1
  simp only [density,weight,dyad,avg,Moving.sq,div_pow,integral_div,
    ←mul_assoc,←Real.rpow_add hp]
  norm_num [Real.rpow_neg hp.le]
  field_simp

theorem drop_integral (hf : Held f) (ha : 0 < a) (hab : a ≤ b) :
    Integrable (dropAt f) (band a b) ∧
    (∫ h, dropAt f h ∂band a b) =
      (∫ h in a..2*a, dyad f h) - ∫ h in b..2*b, dyad f h := by
  have hb := ha.trans_le hab
  have h1 := dyad_ig hf ha hab
  have h2 := dyad_ig hf (show 0 < 2*a by positivity)
    (show 2*a ≤ 2*b by linarith)
  have h3 : IntervalIntegrable (fun h => dyad f (2*h)) volume a b := by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using h2.comp_mul_left (c:=2)
  refine ⟨(h1.sub (h3.const_mul 2)).1,?_⟩
  rw [band,←intervalIntegral.integral_of_le hab]
  unfold dropAt
  rw [intervalIntegral.integral_sub h1 (h3.const_mul 2),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (2:ℝ)≠0),smul_eq_mul]
  linarith only [intervalIntegral.integral_add_adjacent_intervals h1
    (dyad_ig hf hb (by linarith : b ≤ 2*b)), intervalIntegral.integral_add_adjacent_intervals
      (dyad_ig hf ha (by linarith : a ≤ 2*a)) h2]

theorem edge_lower (hf : Held f) (ha : 0 < a) (hL : 0 ≤ L)
    (hl : ∀ h ∈ Icc a (2*a), L ≤ Moving.sq (avg f h)) :
    L/2 ≤ ∫ h in a..2*a, dyad f h := by
  have hab : a ≤ 2*a := by linarith
  have he := intervalIntegral.integral_mono_on (f:=fun _ => L/(2*a)) hab
    intervalIntegrable_const (dyad_ig hf ha hab) (fun h hh =>
      (div_le_div_of_nonneg_left hL (ha.trans_le hh.1) hh.2).trans
        (div_le_div_of_nonneg_right (hl h hh) (ha.trans_le hh.1).le))
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*a-a=a by ring,
    show a*(L/(2*a))=L/2 by field_simp] at he
  exact he

theorem edge_upper (hf : Held f) (hb : 0 < b) (hU : 0 ≤ U)
    (hu : ∀ h ∈ Icc b (2*b), Moving.sq (avg f h) ≤ U) :
    (∫ h in b..2*b, dyad f h) ≤ U := by
  have hab : b ≤ 2*b := by linarith
  have he := intervalIntegral.integral_mono_on (g:=fun _ => U/b) hab (dyad_ig hf hb hab)
    intervalIntegrable_const (fun h hh =>
      (div_le_div_of_nonneg_right (hu h hh) (hb.trans_le hh.1).le).trans
        (div_le_div_of_nonneg_left hU hb hh.1))
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*b-b=b by ring,
    mul_div_cancel₀ _ hb.ne'] at he
  exact he

theorem exit_band (hf : Held f) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ h ∈ Ioc a b, Held (diff f h))
    (hL : 0 ≤ L) (hl : ∀ h ∈ Icc a (2*a), L ≤ Moving.sq (avg f h))
    (hU : 0 ≤ U) (hu : ∀ h ∈ Icc b (2*b), Moving.sq (avg f h) ≤ U) :
    4*(L/2-U) ≤ 13*(∫ h, densityE f h ∂band a b) := by
  obtain ⟨hi,he⟩ := drop_integral hf ha hab
  have hh := (combine hf ha hab hd).1
  trans 4*(∫ h, dropAt f h ∂band a b)
  · rw [he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (edge_lower hf ha hL hl)
      (edge_upper hf (ha.trans_le hab) hU hu)) (by norm_num)
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) (hh.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h he
  exact loss hf (ha.trans he.1) (hd h he)

end Impact.Rate

