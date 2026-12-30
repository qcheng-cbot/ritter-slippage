import Impact.Bins.Patterns
/-! The same gap works for the scale-free quotient, the original
common fee, and unequal positive coefficients. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

variable {v : ℝ → ℝ} {η σ ε δ : ℝ} {N : ℕ}

def near (v : ℝ → ℝ) (δ : ℝ) :=
  -triangle v > 2*(threshold-δ)*(Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v))

theorem opportunity (hv : trips v) (hn : near v δ)
    (h : ∀ w, Scaled w → impact w+2*(threshold-δ)*size w < 0 → Site w 1 N ε δ) :
    0 < benchmark v ∧ Site v (benchmark v) N ε δ := promote h hv.1 hv.2 hn

theorem fees
    (hη : 0 < η) (hσ : 0 < σ) (he : (threshold-δ)^2 ≤ η*σ)
    (hc : triangle v + η*Ritter.A v + σ*Ritter.B v < 0) : near v δ := by
  have ha : 0 ≤ Ritter.A v := A_energy v ▸ energy_nn _
  have hb : 0 ≤ Ritter.B v := B_size v ▸ size_nn _
  have hh : 2*(threshold-δ)*(Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v)) ≤
      η*Ritter.A v+σ*Ritter.B v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
    linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg ha hb),
      sq_nonneg (η*Ritter.A v-σ*Ritter.B v)]
  unfold near
  linarith only [hh,hc]

theorem shared {s : ℝ} (hd : δ < 1/20000) (he : threshold-δ ≤ s)
    (hc : triangle v+s*(Ritter.A v+Ritter.B v) < 0) : near v δ := by
  have hh : 0 < threshold-δ := by linarith only [Witness.lower,hd]
  have hs := hh.trans_le he
  exact fees hs hs ((pow_le_pow_left₀ hh.le he 2).trans_eq (sq _)) (by linarith only [hc])

theorem imbalance (hv : trips v) (hη : 0 < η) (hσ : 0 < σ)
    (hc : triangle v + η*Ritter.A v + σ*Ritter.B v < 0) :
    (η*benchmark v-σ)^2 < 4*(threshold^2-η*σ)*benchmark v := by
  have hnz : ¬v =ᵐ[μ] 0 := by
    intro hz
    obtain ⟨ht,ha,hb⟩ := zero_case hv.1 hz
    simp [ht,ha,hb] at hc
  obtain ⟨ha,hb⟩ := nonzero hv.1 hnz
  rw [←A_energy] at ha
  rw [←B_size] at hb
  have hi : η*Ritter.A v+σ*Ritter.B v <
      2*threshold*(Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v)) := by
    linarith only [sharp hv.1 hv.2 hnz,hc]
  have hh := pow_lt_pow_left₀ hi (by positivity) (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] at hh
  unfold benchmark
  field_simp
  linarith only [hh]

end Impact.Bins

