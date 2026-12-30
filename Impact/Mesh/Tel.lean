import Impact.Mesh.Bend
/-! A bounded first moment of the positive tail suffices. The truncation
at the last possible lag also leaves a small signed mass at the origin. -/
noncomputable section
namespace Impact.Mesh
variable {n : ℕ} {j : ℤ}

theorem step_Icc {l r : ℤ} (h : l ≤ r+1) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc l (r+1), f i = ∑ i ∈ Finset.Icc l r, f i + f (r+1) := by
  have he : Finset.Icc l (r+1) = insert (r+1) (Finset.Icc l r) := by
    ext
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [he,Finset.sum_insert (by simp),add_comm]

theorem start_Icc {l r : ℤ} (h : l ≤ r) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc l r, f i = f l + ∑ i ∈ Finset.Icc (l+1) r, f i := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc h,Finset.sum_insert (by simp)]

theorem aux_anti (hj : 1 ≤ j) : aux (j+1) ≤ aux j := by
  unfold aux
  by_cases he : j%2 = 0
  · rw [if_pos he,if_neg (show (j+1)%2 ≠ 0 by omega)]
    linarith only [weight_anti hj (show j ≤ j+1 by omega),bend (j:=j) (by omega)]
  · rw [if_neg he,if_pos (show (j+1)%2 = 0 by omega),add_sub_cancel_right]
    linarith only [weight_anti hj (show j ≤ j+1 by omega),weight_anti hj (show j ≤ j+1+1 by omega)]

theorem tail_sum (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 2 (n:ℤ), diff j = aux 1 - aux 2 - (aux n - aux (n+1)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.Icc_eq_empty_of_lt]
  | succ n hn ih =>
    push_cast
    rw [step_Icc (by omega),ih,diff,add_sub_cancel_right]
    ring

theorem offset_sum (hn : 1 ≤ n) :
    diff (-1)+diff 0+diff 1 + (∑ j ∈ Finset.Icc 2 (n:ℤ), diff j) =
    aux (n+1) - aux n := by
  rw [tail_sum hn,diff,diff,diff]
  have hm : aux (-1) = 0 := by
    rw [aux,if_neg (by decide),weight_zero (by decide),zero_div]
  have h2 : aux (-2) = 0 := by
    rw [aux,if_pos (by decide),weight_zero (by decide),weight_zero (by decide),weight_zero (by decide)]
    norm_num
  norm_num [hm,h2]
  ring

theorem moment_sum (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 2 (n:ℤ), (j:ℝ)*diff j =
      2*aux 1-aux 2-aux n-n*(aux n-aux (n+1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [Finset.Icc_eq_empty_of_lt]
    ring
  | succ n hn ih =>
    push_cast
    rw [step_Icc (by omega),ih,diff,add_sub_cancel_right]
    push_cast
    ring

theorem moments (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 2 (n:ℤ), (j:ℝ)*diff j) ≤ 2 ∧
      0 ≤ aux n - aux (n+1) ∧ n*(aux n - aux (n+1)) ≤ 2 := by
  have hh := sub_nonneg.mpr (aux_anti (j:=n) (by omega))
  have ha := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hh
  have hm := moment_sum hn
  have hc : 0 ≤ ∑ j ∈ Finset.Icc 2 (n:ℤ), (j:ℝ)*diff j := by
    apply Finset.sum_nonneg
    intro j hj
    have hj' := (Finset.mem_Icc.mp hj).1
    exact mul_nonneg (by exact_mod_cast (show 0 ≤ j by omega)) (diff_nn hj')
  have hu := aux_le 1
  have hb := aux_nn 2
  have hd := aux_nn n
  exact ⟨by linarith only [hm,ha,hu,hb,hd],hh,by linarith only [hm,hc,hu,hb,hd]⟩

theorem diff_bound (j : ℤ) : |diff j| ≤ 2 := by
  unfold diff
  rw [abs_le]
  constructor <;> linarith only [aux_nn (j-1),aux_nn j,aux_nn (j+1),aux_le (j-1),aux_le j,aux_le (j+1)]

end Impact.Mesh
