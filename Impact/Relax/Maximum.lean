import Impact.Relax.Optimum
/-! The supremum over continuous paths is exactly a maximum over
bounded, measurable two-sided mixtures. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax


def scores (M : ℝ) : Set ℝ := {s | ∃ m, Schedule M m ∧ 0 < A m ∧ 0 < B m ∧
  s = -I m/(Real.sqrt (A m)*Real.sqrt (B m))}

theorem score_le {M r : ℝ} (h : r ∈ scores M) : r ≤ 2*threshold := by
  obtain ⟨m,hm,ha,hb,rfl⟩ := h
  let a := Real.sqrt (A m)
  let b := Real.sqrt (B m)
  have pa : 0 < a := Real.sqrt_pos.2 ha
  have pb : 0 < b := Real.sqrt_pos.2 hb
  have ea : a^2 = A m := Real.sq_sqrt ha.le
  have eb : b^2 = B m := Real.sq_sqrt hb.le
  have hk := div_pos pb pa
  have hx := hm.scale_safe hk.le
  rw [←ea,←eb] at hx
  have he : (b/a)*I m + threshold*((b/a)^2*a^2+b^2) = b/a*(I m+2*threshold*(a*b)) := by
    field_simp
    ring
  rw [he] at hx
  exact (div_le_iff₀ (mul_pos pa pb)).2 (by
    change -I m ≤ 2*threshold*(a*b)
    linarith only [nonneg_of_mul_nonneg_right hx hk])

theorem maximum : IsGreatest (scores (Real.sqrt 512)) (sSup Ritter.quotients) := by
  rw [Ritter.xi, Series.exact_series.tsum_eq]
  refine ⟨?_,fun _ h => score_le h⟩
  obtain ⟨m,hm,hl,he,hz⟩ := attained
  have hb : 0 < B m := by linarith
  refine ⟨m,hm,hb.trans_eq he.symm,hb,?_⟩
  rw [he] at hz ⊢
  rw [←sq,Real.sq_sqrt hb.le,eq_div_iff hb.ne']
  linarith only [hz]

end Impact.Relax
