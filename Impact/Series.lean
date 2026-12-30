import Impact.Compute
import Impact.Approximate
/-!
An exact rational series with a uniform geometric tail estimate.
No optimization over real variables occurs in the definition of term.
-/
namespace Impact.Series
open Filter Topology
open Net Numeric

def estimate (k : ℕ) : ℚ :=
  let n := 16^k
  let p := 6*8^k
  algorithm n (16*n^7) p - 1/(p:ℚ)

def partialValue : ℕ → ℚ
  | 0 => 0
  | k+1 => max (partialValue k) (estimate k)
def term (k : ℕ) : ℚ := partialValue (k+1) - partialValue k

noncomputable section
theorem pow_34 : (16:ℝ)^(3/4:ℝ) = 8 := by
  have he : ((16:ℝ)^(3/4:ℝ))^4 = (8:ℝ)^4 := by
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (3/4:ℝ) * ↑(4:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  exact (pow_left_inj₀ (by positivity) (by norm_num) (by decide : 4 ≠ 0)).mp he

theorem ratio (k : ℕ) : ((16:ℝ)^k)^(3/4:ℝ) = (8:ℝ)^k := by
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num),pow_34]

theorem mesh_cost (k : ℕ) :
    1/(16:ℝ)^k + 4/3 * (2/(16:ℝ)^k)^(3/4:ℝ) ≤ 11/3 * (1/8:ℝ)^k := by
  rw [Real.div_rpow (by norm_num) (by positivity),ratio]
  have ht : (2:ℝ)^(3/4:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (3/4:ℝ) ≤ 1)
  have ha : 1/(16:ℝ)^k ≤ (1/8:ℝ)^k := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
  have hb : (2:ℝ)^(3/4:ℝ)/8^k ≤ 2*(1/8:ℝ)^k := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right ht (by positivity)
  linarith only [ha,hb]

theorem estimate_bounds (k : ℕ) :
    (estimate k:ℝ) ≤ threshold ∧ threshold ≤ (estimate k:ℝ) + 4 * (1/8:ℝ)^k := by
  have hn : 0 < (16:ℕ)^k := by positivity
  have ht := algorithm_good _ (size (16^k)) hn (6*8^k) (by positivity)
  have ⟨hl,hu⟩ := enclosure _ hn
  unfold sample at hl hu
  push_cast at ht hu
  have hp : 1/((6:ℝ)*8^k) = 1/6*(1/8:ℝ)^k := by rw [div_pow,one_pow];ring
  rw [hp] at ht
  unfold estimate
  dsimp only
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
end Impact.Series
