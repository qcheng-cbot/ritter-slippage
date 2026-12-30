import Impact.Series
import Impact.Mesh.Grid
/-! Faster asymptotic time grids for the computable rational series. -/
namespace Impact.Accelerated
open Filter Topology
open Net Numeric

def cells (k : ℕ) := if k ≤ 19 then 16^k else 4^(k+19)

def estimate (k : ℕ) : ℚ :=
  let n := cells k
  let p := 6*8^k
  algorithm n (16*n^7) p - 1/(p:ℚ)

def partialValue : ℕ → ℚ
  | 0 => 0
  | k+1 => max (partialValue k) (estimate k)
def term (k : ℕ) : ℚ := partialValue (k+1) - partialValue k

noncomputable section
theorem pow_32 : (4:ℝ)^(3/2:ℝ) = 8 := by
  have he : ((4:ℝ)^(3/2:ℝ))^2 = (8:ℝ)^2 := by
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (3/2:ℝ) * ↑(2:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  exact (pow_left_inj₀ (by positivity) (by norm_num) (by decide : 2 ≠ 0)).mp he

theorem ratio (k : ℕ) : ((4:ℝ)^k)^(3/2:ℝ) = (8:ℝ)^k := by
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num),pow_32]


theorem cells_le (k : ℕ) : cells k ≤ 4^(k+19) ∧ cells k ≤ 16^k := by
  rw [show (16:ℕ)^k = 4^(k+k) by rw [pow_add,← mul_pow]; rfl]
  unfold cells
  split
  · rw [show (16:ℕ)^k = 4^(k+k) by rw [pow_add,← mul_pow]; rfl]
    exact ⟨Nat.pow_le_pow_right (by decide) (by omega),le_rfl⟩
  · exact ⟨le_rfl,Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem mesh_cost (k : ℕ) :
    198000000000000001 / ((4:ℝ)^(k+19))^(3/2:ℝ) ≤ 11/3 * (1/8:ℝ)^k := by
  rw [ratio,pow_add,div_pow,one_pow]
  have hp : (0:ℝ) < 8^k := by positivity
  field_simp
  norm_num

theorem estimate_bounds (k : ℕ) :
    (estimate k:ℝ) ≤ threshold ∧ threshold ≤ (estimate k:ℝ) + 4 * (1/8:ℝ)^k := by
  by_cases h : k ≤ 19
  · simpa only [estimate,cells,if_pos h,Series.estimate] using Series.estimate_bounds k
  have hn : 0 < (4:ℕ)^(k+19) := by positivity
  have ht := algorithm_good _ (size (4^(k+19))) hn (6*8^k) (by positivity)
  have ⟨hl,hu⟩ := Mesh.refined hn
  unfold sample at hl hu
  push_cast at ht hu
  have hp : 1/((6:ℝ)*8^k) = 1/6*(1/8:ℝ)^k := by rw [div_pow,one_pow];ring
  rw [hp] at ht
  simp only [estimate,cells,if_neg h]
  rw [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  push_cast
  rw [hp]
  unfold size at hl hu ht
  constructor <;> linarith only [hl,hu,abs_le.mp ht,mesh_cost k]

theorem partial_le (k : ℕ) : (partialValue k:ℝ) ≤ threshold := by
  induction k with
  | zero => simpa [partialValue] using threshold_nn
  | succ k ih =>
    rw [partialValue,Rat.cast_max]
    exact max_le ih (estimate_bounds k).1

theorem tail (k : ℕ) :
    0 ≤ threshold - (partialValue (k+1):ℝ) ∧
    threshold - (partialValue (k+1):ℝ) ≤ 4 * (1/8:ℝ)^k := by
  refine ⟨sub_nonneg.mpr (partial_le _),?_⟩
  rw [partialValue,Rat.cast_max]
  linarith only [(estimate_bounds k).2,le_max_right (partialValue k:ℝ) (estimate k:ℝ)]

theorem limit : Tendsto (fun k => (partialValue k:ℝ)) atTop (𝓝 threshold) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/8:ℝ)) (by norm_num) (by norm_num)
  have hu : Tendsto (fun k => 4*(1/8:ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 4
  have he := squeeze_zero (fun k => (tail k).1) (fun k => (tail k).2) hu
  simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x:=threshold)).sub he

theorem term_nn (k : ℕ) : 0 ≤ (term k:ℝ) := by
  rw [term,partialValue,Rat.cast_sub,Rat.cast_max]
  exact sub_nonneg.mpr (le_max_left _ _)

theorem finite_sum (n : ℕ) : ∑ k ∈ Finset.range n, (term k:ℝ) = (partialValue n:ℝ) := by
  simp only [term,Rat.cast_sub]
  rw [Finset.sum_range_sub (fun i => (partialValue i:ℝ)),partialValue,Rat.cast_zero,sub_zero]

theorem exact_series : HasSum (fun k => (term k:ℝ)) threshold := by
  rw [hasSum_iff_tendsto_nat_of_nonneg term_nn]
  simp only [finite_sum]
  exact limit

/-- Exact no-manipulation criterion with computable rational coefficients. -/
theorem solution (s : ℝ) : RitterSafe s ↔ (∑' k, (term k:ℝ)) ≤ s := by
  rw [exact_series.tsum_eq,exact_cut]

theorem finite_test (s : ℝ) : RitterSafe s ↔ ∀ n, (partialValue n:ℝ) ≤ s := by
  rw [exact_cut]
  exact ⟨fun h n => (partial_le n).trans h, fun h => le_of_tendsto' limit h⟩

end
end Impact.Accelerated
