import Impact.Floor.Maxima
import Impact.Mesh.Accelerated
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Net Numeric Accelerated

theorem cells_pos (k : ℕ) : 0 < cells k := by unfold cells;split <;> positivity

theorem est_gap (k : ℕ) :
    tiny^3/(2*(4^(k+19))^2) ≤ threshold-(estimate k:ℝ) := by
  have h := cells_pos k
  have he := algorithm_good _ (size (cells k)) h (6*8^k) (by positivity)
  have hd : (estimate k:ℝ) ≤ table (cells k) (size (cells k)) h := by
    rw [estimate]
    rw [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    unfold size at *
    linarith only [(abs_le.mp he).2]
  have hm : (cells k:ℝ) ≤ 4^(k+19) := by exact_mod_cast (cells_le k).1
  apply le_trans _ ((all_grids h).trans
    (sub_le_sub_left (hd.trans (code_le h _)) _))
  exact div_le_div_of_nonneg_left (pow_nonneg tiny_pos.le _) (by
    have hp : (0:ℝ) < cells k := by exact_mod_cast h
    positivity) (by gcongr)

theorem series_gap (k : ℕ) :
    tiny^3/(2*(4^(k+19))^2) ≤ threshold-(partialValue (k+1):ℝ) := by
  induction k with
  | zero =>
    have h := est_gap 0
    have hl : tiny^3/(2*(4^(0+19))^2) ≤ threshold := by
      have he : tiny^3 ≤ 1/10^104 := by
        exact (pow_le_pow_left₀ tiny_pos.le tiny_small 3).trans (by norm_num)
      exact (div_le_self (pow_nonneg tiny_pos.le _) (by norm_num)).trans
        (he.trans (by linarith only [Illustration.lower]))
    rw [partialValue,partialValue,Rat.cast_max,Rat.cast_zero]
    rcases max_choice 0 (estimate 0:ℝ) with ht|ht <;> rw [ht] <;> linarith
  | succ k ih =>
    have hm : tiny^3/(2*(4^(k+1+19))^2) ≤ threshold-(partialValue (k+1):ℝ) :=
      le_trans (div_le_div_of_nonneg_left (pow_nonneg tiny_pos.le _) (by positivity)
        (by gcongr <;> norm_num)) ih
    rw [partialValue,Rat.cast_max]
    rcases max_choice (partialValue (k+1):ℝ) (estimate (k+1):ℝ) with ht|ht <;> rw [ht]
    · exact hm
    exact est_gap (k+1)

end Impact.Floor
