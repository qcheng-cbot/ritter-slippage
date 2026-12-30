import Impact.Fast.History
/-! The total increase in impact at one pruning step. -/
noncomputable section
open Set
namespace Impact.Fast

variable {k : ℕ}

theorem flow_split (p : ℕ) (x z y w : Signal k) :
    flow (early p x + late p y) (early p z + late p w) =
      flow (early p x) (early p z) + flow (late p y) (late p w) +
      flow (late p y) (early p z) := by
  simp only [flow,← Finset.sum_add_distrib,Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i.val < p
  · by_cases hj : j.val < p
    · simp [late,hi,hj]
    · simp [matrix_zero (i:=i) (j:=j) (by omega)]
  · simp [early,hi,mul_add,add_comm]

theorem pred_diff {p : ℕ} {x z w : Signal k} (hx : ∀ i, |x i| ≤ 1)
    (h : ∀ b, |moment p z b - moment p w b| ≤ 3/(D k:ℝ)) :
    |predicted p x z - predicted p x w| ≤
      200 * (N k:ℝ) * ((N k:ℝ) * 36 * (3 / (D k:ℝ))) := by
  simp only [predicted, ← Finset.sum_sub_distrib,← mul_sub]
  have hh : (Fintype.card (Basis k):ℝ) ≤ 200*N k := by exact_mod_cast dimensions k
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity))
  apply sum_bound
  intro b
  rw [abs_mul]
  exact mul_le_mul (response_le hx _ _) (h _) (abs_nonneg _) (by positivity)

def delta (k : ℕ) := 1/(4 * (N k:ℝ)^4)

theorem merge_budget (k : ℕ) :
    3/(D k:ℝ) + 2*((N k:ℝ)*((N k:ℝ)*(288/(D k:ℝ)))) +
      200 * (N k:ℝ) * ((N k:ℝ) * 36 * (3 / (D k:ℝ))) ≤ delta k := by
  have he : (D k:ℝ) = 2^32 * (N k:ℝ)^8 := by
    have h : D k = 2^32 * (N k)^8 := by
      rw [D,degree,show 32*(k+1) = 32 + (4*k)*8 by ring,pow_add,pow_mul,pow2]
    exact_mod_cast h
  have hn : 1 ≤ (N k:ℝ) := by exact_mod_cast N_pos k
  have hp : 0 < (N k:ℝ) := by linarith
  rw [he,delta]
  field_simp
  have h2 := one_le_pow₀ hn (n:=2)
  have h4 := pow_le_pow_right₀ hn (by decide : 2 ≤ (4:ℕ))
  linarith only [h2,h4]

theorem bin_budget (k : ℕ) : 3/(D k:ℝ) ≤ delta k := by
  refine le_trans ?_ (merge_budget k)
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem merge {p : ℕ} {x z x' z' y w : Signal k}
    (hz : ∀ i, |z i| ≤ 1) (hz' : ∀ i, |z' i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hj : |flow (early p x) (early p z) - flow (early p x') (early p z')| ≤ 3/(D k:ℝ))
    (hm : ∀ b, |moment p z b - moment p z' b| ≤ 3/(D k:ℝ)) :
    flow (early p x + late p y) (early p z + late p w) ≤
    flow (early p x' + late p y) (early p z' + late p w) + delta k := by
  rw [flow_split,flow_split]
  linarith only [(abs_le.mp hj).2,(abs_le.mp (future_error hy hz p)).2,
    (abs_le.mp (future_error hy hz' p)).1, (abs_le.mp (pred_diff hy hm)).2, merge_budget k]

end Impact.Fast
