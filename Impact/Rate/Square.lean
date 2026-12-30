import Impact.Rate.Band
/-! Uniform bound for the accumulated error, independent of scale separation. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {a b : ℝ} {f : ℝ → ℝ}

def densityE (f : ℝ → ℝ) (h : ℝ) := exponent h * Moving.energy (diff f h)

theorem combine (hf : Held f) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ h ∈ Ioc a b, Held (diff f h)) :
    Integrable (densityE f) (band a b) ∧
      (∫ h, densityE f h ∂band a b) =
        (∫ p, quad (bumpAt a) f p ∂pairs) - (∫ p, quad (bumpAt b) f p ∂pairs) := by
  have hi := action_ig hf.nice ha hab
  have he : (fun h => ∫ p, action f p h ∂pairs) =ᵐ[band a b] densityE f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    simp only [action,integral_const_mul,densityE,energy_shift hf (hd h hh)]
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  rw [←integral_congr_ae he,←integral_integral_swap hi,←integral_sub (young_bump ha hf).1
    (young_bump (ha.trans_le hab) hf).1]
  apply integral_congr_ae
  filter_upwards [away] with p hp
  simp only [action,quad,←mul_assoc (exponent _) (gapK _ _),integral_mul_const,band,
    gap_band ha hab (sub_ne_zero.mpr hp),sub_mul]

theorem square_estimate (hf : Held f) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ h ∈ Ioc a b, Held (diff f h)) :
    Integrable (densityE f) (band a b) ∧
      (∫ h, densityE f h ∂band a b) ≤ 2*total*Moving.sq f := by
  obtain ⟨hi,he⟩ := combine hf ha hab hd
  refine ⟨hi,?_⟩
  rw [he]
  linarith only [(abs_le.mp (young_bump ha hf).2).2,
    (abs_le.mp (young_bump (ha.trans_le hab) hf).2).1]

end Impact.Rate

