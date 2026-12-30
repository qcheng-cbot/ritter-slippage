import Impact.Weave.Geometric
/-! Pass to the limit of Haar derivatives in L¹ and integrate the series on every subinterval. -/
noncomputable section
namespace Impact.Weave
open Mesh Phase Relax MeasureTheory Set Topology Filter
variable {f : ℝ → ℝ} {F₀ : ℕ → ℝ → ℝ} {M : ℝ}

abbrev day := volume.restrict unit.dom
abbrev Derivatives := Lp ℝ 1 day

def sectionSum (s t : ℝ) : Derivatives →+ ℝ where
  toFun u := ∫ x in Ioc s t, u x ∂day
  map_zero' := by
    rw [integral_congr_ae (ae_restrict_of_ae (s:=Ioc s t) (Lp.coeFn_zero ℝ 1 day))]
    simp
  map_add' u v := by
    rw [integral_congr_ae (ae_restrict_of_ae (s:=Ioc s t) (Lp.coeFn_add u v))]
    exact integral_add (L1.integrable_coeFn u |>.integrableOn) (L1.integrable_coeFn v |>.integrableOn)

theorem section_cont (s t : ℝ) : Continuous (sectionSum s t) :=
  continuous_setIntegral (Ioc s t)

theorem section_integral (u : Derivatives) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) :
    sectionSum s t u = ∫ x in Ioc s t, u x := by
  change (∫ x in Ioc s t, u x ∂volume.restrict unit.dom) = _
  rw [Measure.restrict_restrict_of_subset (show Ioc s t ⊆ unit.dom from Ioc_subset_Ioc hs ht)]

theorem Density.derivatives (hf : Density f M) :
    ∃ u : Derivatives, ‖u‖ ≤ M ∧ ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ 1 →
    sectionSum s t u = f t-f s := by
  obtain ⟨g,hg,ha,he⟩ := hf
  have hi : Integrable g day := hg
  refine ⟨hi.toL1 g,?_,?_⟩
  · rw [L1.norm_of_fun_eq_integral_norm]
    simp only [Real.norm_eq_abs]
    exact ha
  · intro s t hs hst ht
    rw [he hs hst ht,section_integral _ hs ht]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono
      (show Ioc s t ⊆ unit.dom from Ioc_subset_Ioc hs ht) le_rfl) hi.coeFn_toL1)

theorem limit_density (h0 : Density (F₀ 0) M)
    (hd : ∀ k, Density (fun t => F₀ (k+1) t - F₀ k t) (fee k))
    (hc : ∀ t ∈ Icc (0:ℝ) 1, Tendsto (fun k => F₀ k t) atTop (𝓝 (f t))) :
    Density f (M+4*10^14) := by
  obtain ⟨b,hb,h0'⟩ := h0.derivatives
  choose u hu he using (fun k => (hd k).derivatives)
  have hh := fee_sum.summable.of_norm_bounded hu
  let v := ∑' k, u k
  refine ⟨(b+v:Derivatives),L1.integrable_coeFn _,?_,?_⟩
  · have hn : ‖b+v‖ ≤ M+4*10^14 :=
      (norm_add_le b v).trans (add_le_add hb (tsum_of_norm_bounded fee_sum hu))
    rw [L1.norm_eq_integral_norm] at hn
    simp only [Real.norm_eq_abs] at hn
    exact hn
  · intro s t hs hst ht
    rw [←section_integral _ hs ht,map_add,h0' hs hst ht]
    have hi : Tendsto (fun k => ∑ j ∈ Finset.range k, sectionSum s t (u j)) atTop
        (𝓝 (sectionSum s t v)) :=
      (hh.hasSum.map (sectionSum s t) (section_cont _ _)).tendsto_sum_nat
    have ht' := (hc t ⟨hs.trans hst,ht⟩).sub (hc s ⟨hs,hst.trans ht⟩)
    have heq (k : ℕ) : (∑ j ∈ Finset.range k, sectionSum s t (u j)) =
        F₀ k t-F₀ k s-(F₀ 0 t-F₀ 0 s) := by
      rw [←Finset.sum_range_sub (fun j => F₀ j t-F₀ j s) k]
      apply Finset.sum_congr rfl
      intro j _
      rw [he j hs hst ht]
      ring
    simp_rw [heq] at hi
    linarith only [tendsto_nhds_unique hi (ht'.sub_const (F₀ 0 t-F₀ 0 s))]

end Impact.Weave
