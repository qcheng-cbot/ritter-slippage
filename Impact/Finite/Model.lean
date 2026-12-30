import Impact.Finite.Reduction
/-! Identify the full-domain model with the triangular integral, including
for representatives which are only measurable up to null sets. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.FiniteRate
open Strict Relax

variable {v w : ℝ → ℝ}

theorem of_cont (hv : ContinuousOn v (Icc 0 1)) : Sq v := by
  apply (memLp_two_iff_integrable_sq ((hv.mono unit.sub).aestronglyMeasurable unit.meas)).2
  exact (hv.pow 2).integrableOn_Icc.mono_set unit.sub

theorem triangle_eq (hv : Sq v) : impact v = triangle v := by
  rw [impact,(forward hv (signed hv)).2, Cell.mass_eq]
  apply intervalIntegral.integral_congr
  intro t ht
  change t ∈ uIcc (0:ℝ) 1 at ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  congr 1
  let f := fun u => G (t-u) * root (v u)
  have hi : IntegrableOn f unit.dom := (past_k t).integrable_mul (signed hv)
  have hs : (∫ u in t..(1:ℝ), f u) = 0 := by
    rw [intervalIntegral.integral_of_le ht.2]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    dsimp only [f]
    rw [G_zero (sub_nonpos.mpr hu.1.le),zero_mul]
  have h0t : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hi.mono_set (Ioc_subset_Ioc le_rfl ht.2))
  have ht1 : IntervalIntegrable f volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).2 (hi.mono_set (Ioc_subset_Ioc ht.1 le_rfl))
  change unit.mass f = _
  rw [unit.mass_eq, show unit.a = 0 from rfl,show unit.b = 1 from rfl,
    ←intervalIntegral.integral_add_adjacent_intervals h0t ht1,hs,add_zero]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  dsimp only [f,G]
  rw [posPow_of_nonneg _ (sub_nonneg.mpr hu.2),root_formula]

theorem impact_eq (h : v =ᵐ[μ] w) : impact v = impact w := by
  apply integral_congr_ae
  have ha : (v ∘ Prod.fst) =ᵐ[μ.prod μ] (w ∘ Prod.fst) :=
    Measure.quasiMeasurePreserving_fst.ae_eq h
  have hb : (v ∘ Prod.snd) =ᵐ[μ.prod μ] (w ∘ Prod.snd) :=
    Measure.quasiMeasurePreserving_snd.ae_eq h
  filter_upwards [ha,hb] with p hp hq
  simp only [Function.comp_apply] at hp hq
  simp only [integrand,hp,hq]

theorem energy_eq (h : v =ᵐ[μ] w) : energy v = energy w :=
  integral_congr_ae (h.mono fun _ h1 => congrArg (·^2) h1)

theorem size_eq (h : v =ᵐ[μ] w) : size v = size w :=
  integral_congr_ae (h.mono fun _ h1 => congrArg abs h1)

theorem nonzero (hv : Sq v) (hn : ¬v =ᵐ[μ] 0) : 0 < energy v ∧ 0 < size v := by
  constructor
  · apply (energy_nn v).lt_of_ne
    intro he
    have hh := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (v t))
      hv.integrable_sq).mp he.symm
    apply hn
    filter_upwards [hh] with t ht
    exact sq_eq_zero_iff.mp ht
  apply (size_nn v).lt_of_ne
  intro he
  have hh := (integral_eq_zero_iff_of_nonneg (fun t => abs_nonneg (v t))
    (integr hv).abs).mp he.symm
  apply hn
  filter_upwards [hh] with t ht
  exact abs_eq_zero.mp ht

theorem A_energy (v : ℝ → ℝ) : Ritter.A v = energy v := (unit.mass_eq _).symm
theorem B_size (v : ℝ → ℝ) : Ritter.B v = size v := (unit.mass_eq _).symm

end Impact.FiniteRate
