import Impact.Weave.Excess
/-! Dyadic decay of the auxiliary weights follows from the exact merge identity.
It controls the entire bisection cost, even far from the diagonal. -/
noncomputable section
namespace Impact.Weave
open Mesh Finset
variable {n a : ℕ} {m j u : ℤ}

theorem aux_half (hj : 1 ≤ j) : weight j/2 ≤ aux j := by
  unfold aux
  split
  next he => linarith only [bend (j:=j) (by omega)]
  next => exact le_rfl

theorem aux_shrink (a : ℕ) : aux (2^a) ≤ (6/7:ℝ)^a := by
  induction a with
  | zero => simpa using aux_le 1
  | succ a ih =>
    rw [pow_succ',aux_even,pow_succ']
    have he : 1 ≤ (2:ℤ)^a := one_le_pow₀ (by decide)
    have hr : 0 ≤ ρ := le_trans (by norm_num) rho_bounds.1
    linarith only [mul_le_mul_of_nonneg_left ((aux_half he).trans ih) hr,
      mul_le_mul_of_nonneg_right rho_bounds.2 (by positivity : 0 ≤ (6/7:ℝ)^a)]

def strip (m u : ℤ) :=
  ∑ j ∈ Icc 2 u, (max (j-m) 0 : ℤ) * diff j

theorem strip_zero (hu : u ≤ m) : strip m u = 0 := by
  apply sum_eq_zero
  intro j hj
  have he := (mem_Icc.mp hj).2.trans hu
  rw [max_eq_right (sub_nonpos.mpr he),Int.cast_zero,zero_mul]

theorem strip_sum (hm : 1 ≤ m) (hu : m ≤ u) :
    strip m u = aux m - aux u - ((u:ℝ)-m)*(aux u-aux (u+1)) := by
  induction u,hu using Int.le_induction with
  | base => rw [strip_zero le_rfl];ring
  | succ u hu ih =>
    unfold strip at ih ⊢
    rw [step_Icc (by omega),ih,max_eq_left (by omega),diff,add_sub_cancel_right]
    push_cast
    ring

theorem strip_nn (m u : ℤ) : 0 ≤ strip m u := by
  apply sum_nonneg
  intro j hj
  exact mul_nonneg (by exact_mod_cast (le_max_right (j-m) 0)) (diff_nn (mem_Icc.mp hj).1)

theorem strip_le (hm : 1 ≤ m) (u : ℤ) : strip m u ≤ aux m := by
  rcases le_total m u with hu|hu
  · rw [strip_sum hm hu]
    have he : (m:ℝ) ≤ u := by exact_mod_cast hu
    linarith only [aux_nn u,mul_nonneg (sub_nonneg.mpr he)
      (sub_nonneg.mpr (aux_anti (hm.trans hu)))]
  · rw [strip_zero hu]
    exact aux_nn _

theorem tail_aux (a : ℕ) : aux (2^(a+1)) +
    (((2:ℤ)^(a+1)):ℝ)*(aux (2^(a+1))-aux (2^(a+1)+1)) ≤ 2*(6/7:ℝ)^a := by
  have hm := one_le_pow₀ (a:=(2:ℤ)) (by decide) (n:=a)
  have he := strip_nn (2^a) (2^(a+1))
  rw [strip_sum hm (by rw [pow_succ];omega)] at he
  rw [pow_succ] at he ⊢
  push_cast at he ⊢
  rw [pow_succ (2:ℝ)]
  linarith only [he,aux_shrink a,aux_nn (2^a*2)]

theorem credit_total (a : ℕ) (u : ℤ) :
    ∑ j ∈ Icc 2 u, (credit a j:ℝ)*diff j ≤ 7 := by
  simp only [credit,Int.cast_sum,sum_mul]
  rw [sum_comm]
  have hi : ∑ i ∈ range a, strip (2^i) u ≤ (7:ℝ)-7*(6/7:ℝ)^a := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      have he := (strip_le (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n:=a)) u).trans (aux_shrink a)
      rw [sum_range_succ,pow_succ]
      linarith only [he,ih]
  exact hi.trans (sub_le_self _ (by positivity))

end Impact.Weave
