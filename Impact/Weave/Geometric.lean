import Impact.Weave.Logarithm
/-! Iteration with the improved budget makes the Haar layers summable. -/
noncomputable section
namespace Impact.Weave
open Mesh Phase Relax
variable {m : ℝ → Mix} {n : ℕ} {h : ℝ} {K : ℝ → ℝ → ℝ → ℝ}

theorem root_drop (hh : 0 < h) : root4 (h/2) ≤ 6/7 * root4 h := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_nonneg (by norm_num) (root_pos hh).le)
  rw [mul_pow,root_four hh,root_four (half_pos hh)]
  linarith only [hh]

theorem log_step (k : ℕ) :
    budgetLog (2*2^(k+1)) ≤ 9/8 * budgetLog (2*2^k) := by
  unfold budgetLog
  rw [← pow_succ' (2:ℕ),← pow_succ' (2:ℕ) k,Nat.log_pow (by decide),Nat.log_pow (by decide)]
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) k]

theorem log_pos (n : ℕ) : 0 ≤ budgetLog n := by unfold budgetLog;positivity

theorem dy_log (k : ℕ) : root4 (dy k/2) * budgetLog (2*2^k) ≤
    2*10^11*((99/100:ℝ)^3)^k := by
  induction k with
  | zero =>
    have he : root4 (dy 0) = 1 := by norm_num [dy,root4,rad]
    have hg := root_drop (dy_nn 0)
    rw [he] at hg
    norm_num [budgetLog,show Nat.log 2 2 = 1 by simpa using Nat.log_pow (by decide : 1 < 2) 1]
    linarith only [hg]
  | succ k ih =>
    rw [dy_succ]
    have he := mul_le_mul (root_drop (half_pos (dy_nn k))) (log_step k)
      (log_pos _) (mul_nonneg (by norm_num) (root_pos (half_pos (dy_nn k))).le)
    rw [pow_succ ((99/100:ℝ)^3)]
    linarith only [ih,he,show 0 ≤ ((99/100:ℝ)^3)^k by positivity]

def fee (k : ℕ) := 4*10^12*(99/100:ℝ)^k

theorem second_pass (hm : Best m) (k : ℕ) :
    load (X m) (2^k) (dy k/2) + load (Z m) (2^k) (dy k/2) ≤ fee k := by
  rw [fee,mul_assoc]
  apply loads hm (log_rates hm) (dy_step k) (by positivity)
  rw [mul_pow,←pow_mul (99/100:ℝ),mul_comm k (3:ℕ),pow_mul (99/100:ℝ)]
  linarith only [dy_log k,show 0 ≤ ((99/100:ℝ)^3)^k by positivity]

theorem fee_sum : HasSum fee (4*10^14:ℝ) := by
  have he := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num)).mul_left
    (4*10^12)
  convert he using 1
  norm_num

theorem layers (hk : PulseLaw K) {f : ℝ → ℝ}
    (hl : ∀ k, load f (2^k) (dy k/2) ≤ fee k) (k : ℕ) :
    Density (fun t => coarse K f (k+1) t - coarse K f k t) (fee k) := by
  simp only [coarse,dy_succ,pow_succ' (2:ℕ)]
  exact (hk.detail f (2^k) (dy k)).weaken (hl k)

end Impact.Weave
