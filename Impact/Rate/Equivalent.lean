import Impact.Rate.Truncate
/-! Equality of the two restricted cutoffs at every block count. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax
open Strict FiniteRate

variable {M : ℕ} {s : ℝ} {P : Class} {v : ℝ → ℝ}

theorem extend_nice (h : Range P) (ha : allowed P M s)
    (hv : Nice v) (hb : unit.mass v=0) (hB : Bins.Blocks v M) :
    0 ≤ Strict.value v s := by
  by_cases hn : v =ᵐ[μ] 0
  · exact (zero_value hn s).ge
  obtain ⟨z,hz⟩ := polish_blocks hB
  obtain ⟨C,hv'⟩ := hv
  have hl := (polish_dom hv' z).neutralized hb (nonzero (nice_sq ⟨_,hv'⟩) hn).2
  apply ge_of_tendsto' (hl.value s)
  intro n
  have hr := polish_cont ⟨_,hv'⟩ z (step_pos n)
  have hr' := neutral_cont hr
  have hu := neutral_bal (of_cont hr.continuousOn)
  rw [value_interval (hl.terms n)]
  exact ha.2 _ (h.lower _ ⟨hr',hu⟩) (neutral_blocks (hz _ (step_pos n)))

theorem extend_meas (h : Range P) (ha : allowed P M s)
    (hv : Sq v) (hm : Measurable v) (hb : unit.mass v=0) (hB : Bins.Blocks v M) :
    0 ≤ Strict.value v s := by
  by_cases hn : v =ᵐ[μ] 0
  · exact (zero_value hn s).ge
  have hd := trim_dom hv hm
  have hl := hd.neutralized hb (nonzero hv hn).2
  exact ge_of_tendsto' (hl.value s) fun n =>
    extend_nice h ha (neutral_nice (trim_nice hm n)) (neutral_bal (hd.terms n))
      (neutral_blocks (trim_blocks hB n))

theorem extend_all (h : Range P) (ha : allowed P M s) : allowed FiniteRate.trips M s := by
  refine ⟨ha.1,fun v hv hB => ?_⟩
  have hb := (unit.mass_eq v).trans hv.2
  let u := hv.1.1.mk v
  have he : v =ᵐ[μ] u := hv.1.1.ae_eq_mk
  have hu : Sq u := MemLp.ae_eq he hv.1
  have hm : Measurable u := hv.1.1.measurable_mk
  have hh : unit.mass u=0 := (integral_congr_ae he).symm.trans hb
  rw [←value_interval hv.1,value_unchanged he]
  exact extend_meas h ha hu hm hh (transport hB he)

theorem Range.same (h : Range P) (M : ℕ) : fee P M = fee FiniteRate.trips M :=
  le_antisymm (fee_mono finite_range h.upper M) (fee_le (extend_all h (h.at_fee M)))

theorem same (M : ℕ) : fee Ritter.trip M = fee FiniteRate.trips M :=
  continuous_range.same M

end Impact.Rate

