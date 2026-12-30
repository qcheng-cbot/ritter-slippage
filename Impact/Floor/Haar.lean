import Impact.Floor.Window
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {j : ℤ}

def jump (j : ℤ) := weight (2*j+1)/(4*ρ)
def contrast (j : ℤ) := jump j-jump (j-1)

theorem jump_nn (j : ℤ) : 0 ≤ jump j :=
  div_nonneg (weight_nn _) (by linarith only [rho_bounds.1])

theorem jump_zero (hj : j < 0) : jump j=0 := by
  rw [jump,weight_zero (by omega),zero_div]

theorem contrast_zero (hj : j < 0) : contrast j=0 := by
  rw [contrast,jump_zero hj,jump_zero (by omega),sub_zero]

theorem jump_scale (n : ℕ) :
    G ((n:ℝ)+1)/4 ≤ jump n ∧ jump n ≤ G ((n:ℝ)+1) := by
  have hj : 0 < (2*(n:ℤ)+1) := by omega
  have he := lower_W hj
  have hf := upper_W hj.le
  push_cast at he hf
  have hk : G (2*(n:ℝ)+1+1)=ρ*G ((n:ℝ)+1) := by
    rw [show 2*(n:ℝ)+1+1 = 2*(n+1:ℝ) by ring,G_scale (by norm_num) (by positivity),G2]
  rw [hk] at he hf
  have hp : 0 < 4*ρ := by linarith only [rho_bounds.1]
  rw [jump,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [he,hf,weight_nn (2*(n:ℤ)+1)]

theorem contrast_nonpos (hj : 1 ≤ j) : contrast j ≤ 0 := by
  rw [contrast,jump,jump]
  exact sub_nonpos.mpr (div_le_div_of_nonneg_right (weight_anti (by omega) (by omega))
    (by linarith only [rho_bounds.1]))

theorem contrast_tel (n : ℕ) :
    (∑ j ∈ range (n+1), contrast j) = jump n := by
  induction n with
  | zero => simp [contrast,jump_zero (show (-1:ℤ) < 0 by decide)]
  | succ n ih =>
    rw [sum_range_succ,ih,contrast,Nat.cast_succ,add_sub_cancel_right];ring

theorem inc_G (n : ℕ) :
    rad ((n:ℝ)+1)-rad n ≤ G ((n:ℝ)+1) := by
  rw [rad_as (by positivity : (0:ℝ) ≤ (n:ℝ)+1),rad_as (Nat.cast_nonneg _)]
  by_cases he : n=0
  · simp [he]
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  linarith only [mul_le_mul_of_nonneg_left (G_anti hn (show (n:ℝ) ≤ n+1 by linarith)) hn.le]

theorem haar_moment (n : ℕ) :
    (∑ j ∈ range (n+1), |contrast j| * rad j) + jump n * rad n ≤
      ∑ j ∈ range n, G ((j:ℝ)+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [sum_range_succ]
    rw [sum_range_succ,Nat.cast_succ,Nat.cast_succ,
      abs_of_nonpos (contrast_nonpos (by omega)),contrast,add_sub_cancel_right]
    have ht := mul_le_mul_of_nonneg_left (inc_G n) (jump_nn n)
    have hh := mul_le_mul_of_nonneg_right (jump_scale n).2 (G_nn ((n:ℝ)+1))
    linarith only [ht,hh,ih]

end Impact.Floor
