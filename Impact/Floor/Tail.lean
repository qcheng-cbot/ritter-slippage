import Impact.Floor.Powers
noncomputable section
open Set MeasureTheory
namespace Impact.Floor
open Phase Mesh
variable {i : ℤ}

theorem lower_W (hi : 0 < i) : G (i+1) ≤ weight i := by
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  rw [weight_int]
  calc
    _ = unit.mass (fun _ => G (i+1)) := by simp [Cell.mass_const]
    _ ≤ _ := by
      apply unit.mass_mono continuous_const (rowFee_cont _)
      intro t ht
      have h0 : unit.mass (fun _ => G (i+1)) = G (i+1) := by simp [Cell.mass_const]
      exact h0.ge.trans (setIntegral_mono_on (unit.intg continuous_const)
        (G_intL _ _) unit.meas (fun u hu => by
        change 0 < t ∧ t ≤ 1 at ht
        change 0 < u ∧ u ≤ 1 at hu
        apply G_anti <;> linarith))

theorem upper_W' (hi : 2 ≤ i) : weight i ≤ G (i-1) := by
  have h1 : (2:ℝ) ≤ i := by exact_mod_cast hi
  rw [weight_int]
  calc
    _ ≤ unit.mass (fun _ => G (i-1)) := by
      apply unit.mass_mono (rowFee_cont _) continuous_const
      intro t ht
      have h0 : unit.mass (fun _ => G (i-1)) = G (i-1) := by simp [Cell.mass_const]
      refine le_trans ?_ h0.le
      apply setIntegral_mono_on (G_intL _ _) (unit.intg continuous_const) unit.meas
      intro u hu
      change 0 < t ∧ t ≤ 1 at ht
      change 0 < u ∧ u ≤ 1 at hu
      apply G_anti <;> linarith
    _ = _ := by simp [Cell.mass_const]

theorem upper_W (hi : 0 ≤ i) : weight i ≤ 2 * G (i+1) := by
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with h|h|h
  · subst i;norm_num [G_one,weight_diag]
  · subst i
    rw [weight_one, Int.cast_one,show (1:ℝ)+1=2 by norm_num,G2]
    linarith [rho_bounds.2,rho_bounds.1]
  have h1 : (2:ℝ) ≤ i := by exact_mod_cast h
  have he := G_anti (x:=(i:ℝ)+1) (y:=3*(i-1)) (by linarith) (by linarith)
  rw [G_scale (by norm_num) (by linarith)] at he
  apply (upper_W' h).trans
  linarith only [he,mul_le_mul_of_nonneg_right G3 (G_nn (i-1))]

theorem sqrt_delta {x : ℝ} (hx : 0 ≤ x) :
    G (x+1)^2 ≤ 2*(Real.sqrt (x+1) - Real.sqrt x) := by
  have ht : 0 < x+1 := by linarith
  have he := Real.sq_sqrt ht.le
  have h := Real.sq_sqrt hx
  rw [G_sq ht]
  apply (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 ht)).2
  linarith only [he,h,sq_nonneg (Real.sqrt (x+1)-Real.sqrt x)]

theorem G_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, G ((i:ℝ)+1)^2 ≤ 2*Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith only [ih,sqrt_delta (Nat.cast_nonneg (α:=ℝ) n)]

theorem energy_W (n : ℕ) :
    ∑ i ∈ Finset.range n, weight i ^ 2 ≤ 8*Real.sqrt n := by
  have h : ∀ i : ℕ, weight i^2 ≤ 4 * G ((i:ℝ)+1)^2 := by
    intro i
    have he := pow_le_pow_left₀ (weight_nn i) (upper_W (Int.natCast_nonneg i)) 2
    push_cast at he
    linarith only [he]
  apply le_trans (Finset.sum_le_sum (s:=Finset.range n) fun i _ => h i)
  rw [←Finset.mul_sum]
  linarith only [G_sum n]

end Impact.Floor
