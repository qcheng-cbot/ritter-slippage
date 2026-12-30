import Impact.Horizon.Range

/-! Restoring impact amplitude, reference speed and trading horizon. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Horizon
open Ritter

def lastTime (κ η σ : ℝ) := (η*σ/(κ*threshold)^2)^(2/3:ℝ)

variable {T κ η σ : ℝ}

theorem cutoff_sq (hT : 0 < T) (κ : ℝ) :
    (cutoff T κ)^2 = T^(3/2:ℝ) * (κ*threshold)^2 := by
  have he : T^(3/2:ℝ) = (T^(3/4:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hT.le _ 2]
    norm_num
  rw [cutoff,tilt,he]
  ring

theorem horizon_test (hT : 0 < T) (hk : 0 < κ) (hη : 0 < η) (hσ : 0 ≤ σ) :
    safe T κ η σ ↔ T ≤ lastTime κ η σ := by
  have hz : 0 < (κ*threshold)^2 := pow_pos (mul_pos hk strict_pos) _
  have hw : 0 ≤ η*σ/(κ*threshold)^2 :=
    div_nonneg (mul_nonneg hη.le hσ) hz.le
  rw [test hT hk hη,cutoff_sq hT,← le_div_iff₀ hz,lastTime]
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hT.le (3/2:ℝ)) hw (by norm_num : (0:ℝ) < 2/3),
      ← Real.rpow_mul hT.le,show (3/2:ℝ)*(2/3) = 1 by norm_num,Real.rpow_one]

theorem physical {a ref : ℝ} (hT : 0 < T) (ha : 0 < a) (hr : 0 < ref) (hη : 0 < η) (σ : ℝ) :
    safe T (a * Real.sqrt ref) η σ ↔
      a^2 * ref * T^(3/2:ℝ) * (∑' k, (Series.term k:ℝ))^2 ≤ η * σ := by
  rw [test hT (mul_pos ha (Real.sqrt_pos.2 hr)) hη,cutoff_sq hT, Series.exact_series.tsum_eq]
  rw [mul_pow (a * _),mul_pow a,Real.sq_sqrt hr.le]
  ring_nf

theorem last_exact (hk : 0 < κ) (hη : 0 < η) (hσ : 0 < σ) :
    0 < lastTime κ η σ ∧ safe (lastTime κ η σ) κ η σ ∧
      ∀ T : ℝ, lastTime κ η σ < T → ∃ v, roundTrip T v ∧ total T κ η σ v < 0 := by
  have ht : 0 < lastTime κ η σ :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hη hσ) (pow_pos (mul_pos hk strict_pos) _)) _
  refine ⟨ht,(horizon_test ht hk hη hσ.le).2 le_rfl,?_⟩
  intro T hT
  have hn : ¬ safe T κ η σ := mt (horizon_test (ht.trans hT) hk hη hσ.le).1 hT.not_ge
  unfold safe at hn
  push Not at hn
  exact hn

end Impact.Horizon

