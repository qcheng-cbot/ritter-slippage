import Impact.Mesh.Flux
/-! The one-sided weight sequence has bounded total variation, with
separate terms for the diagonal and the first lag. -/
noncomputable section
namespace Impact.Mesh
open Finset
variable {R : ℤ → ℝ} {M : ℝ}

theorem weight_tv (n : ℕ) :
    ∑ j ∈ Icc 1 (n:ℤ), |weight j-weight (j+1)| = weight 1 - weight (n+1) := by
  induction n with
  | zero => norm_num [Icc_eq_empty_of_lt]
  | succ n ih =>
    push_cast
    rw [step_Icc (by omega),ih,abs_of_nonneg
      (sub_nonneg.mpr (weight_anti (by omega) (by omega)))]
    ring

theorem delta_sum (hs : Short R) (hb : ∀ j, |R j| ≤ M) :
    |∑' j, (weight j-weight (j+1))*R j| ≤ 6*M := by
  obtain ⟨n,hn⟩ := hs
  have he : ∀ j ∉ Icc (-1) (n:ℤ), (weight j-weight (j+1))*R j = 0 := by
    intro j hj
    simp only [mem_Icc] at hj
    by_cases h : j < -1
    · rw [weight_zero (by omega),weight_zero (by omega),sub_zero,zero_mul]
    rw [hn j (by omega),mul_zero]
  rw [tsum_eq_sum he]
  have hh (j : ℤ) : |weight j-weight (j+1)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [weight_nn j,weight_nn (j+1),weight_le j,weight_le (j+1)]
  have total : (∑ j ∈ Icc (-1) (n:ℤ), |weight j-weight (j+1)|) ≤ 6 := by
    rw [start_Icc (by omega),show (-1:ℤ)+1=0 by decide,start_Icc (by omega),zero_add,weight_tv]
    have hu := hh (-1)
    have hv := hh 0
    norm_num at hu hv
    linarith only [hu,hv,weight_nn (n+1),weight_le 1]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right total
    ((abs_nonneg _).trans (hb 0))))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

theorem delta_back (hs : Short R) (hb : ∀ j, |R j| ≤ M) :
    |∑' j, (weight j*R j-weight j*R (j+(-1)))| ≤ 6*M := by
  have hh := delta_sum hs hb
  simp_rw [sub_mul] at hh
  rw [(hs.left weight).sum.tsum_sub (hs.left _).sum] at hh
  rw [(hs.left weight).sum.tsum_sub ((hs.shift (-1)).left weight).sum]
  rw [←trans_sum (fun j => weight j*R (j+(-1))) 1]
  simpa only [add_neg_cancel_right] using hh

theorem delta_front (hs : Short R) (hb : ∀ j, |R j| ≤ M) :
    |∑' j, (weight j*R j-weight j*R (j+1))| ≤ 6*M := by
  have hh := delta_back (hs.shift 1) (fun i => hb (i+1))
  simp only [neg_add_cancel_right] at hh
  rw [← abs_neg,← tsum_neg]
  simp_rw [neg_sub]
  exact hh

end Impact.Mesh
