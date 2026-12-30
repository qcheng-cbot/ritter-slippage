import Impact

/-! Alternative rational series with a bound on the error due to time discretization. -/
open Set MeasureTheory
namespace Impact.Ritter

theorem grid_convergence (n : ℕ) (hn : 0 < n) :
    0 ≤ critical - grid_threshold n hn ∧
    critical - grid_threshold n hn ≤ 198000000000000000/(n:ℝ)^(3/2:ℝ) := by
  rw [critical_eq]
  exact grid_rate hn

theorem finite_grid (n : ℕ) (hn : 0 < n) :
    Net.table n (16*n^7) hn ≤ critical ∧
    critical ≤ Net.table n (16*n^7) hn + 198000000000000001/(n:ℝ)^(3/2:ℝ) := by
  rw [critical_eq]
  exact Mesh.refined hn

theorem at_cut (n : ℕ) (hn : 0 < n) (s : ℝ) :
    0 ≤ s ∧ (∀ w, (equal n hn).Balanced w →
    0 ≤ (equal n hn).J w + s * (equal n hn).D w) ↔ grid_threshold n hn ≤ s :=
  grid_cutoff hn s

/-- A strict, uniform gap for every finite grid, including arbitrary
real time-sharing coefficients and any finite code resolution. -/
theorem grid_strict (n : ℕ) (hn : 0 < n) :
    let δ : ℝ := 1/10^680
    0 < δ^3/(2*(n:ℝ)^2) ∧
    δ^3/(2*(n:ℝ)^2) ≤ critical-grid_threshold n hn ∧
    critical-grid_threshold n hn ≤ 198000000000000000/(n:ℝ)^(3/2:ℝ) := by
  rw [critical_eq]
  refine ⟨?_,Floor.all_grids hn,(grid_rate hn).2⟩
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  positivity

theorem grid_reserve (n : ℕ) (hn : 0 < n) (w : Fin n → Mix) (hw : (equal n hn).Balanced w) :
    (1/10^680:ℝ)^3/(2*(n:ℝ)^2)*(equal n hn).D w ≤
      (equal n hn).J w + critical*(equal n hn).D w := by
  rw [critical_eq]
  exact Floor.reserve hn hw

theorem code_strict (n M : ℕ) (hn : 0 < n) :
    Net.table n M hn ≤ grid_threshold n hn ∧ grid_threshold n hn < critical := by
  rw [critical_eq]
  exact ⟨Floor.code_le hn M,Floor.too_small hn⟩

theorem grid_grows (n : ℕ) (hn : 0 < n) (h : 10^680 ≤ n) :
    (1/10^680:ℝ)/(2*(n:ℝ)^2) ≤ grid_threshold (n*2) (Nat.mul_pos hn (by decide)) -
      grid_threshold n hn := by
  have hm : (Floor.magnify:ℝ) ≤ n := Nat.cast_le.mpr h
  have hd : Floor.Small n (1/(n:ℝ)) := by
    refine ⟨Mesh.Step.of_nat hn,?_⟩
    rw [Floor.tiny_eq]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr Floor.magnify_pos) hm
  exact (show Floor.tiny/(2*(n:ℝ)^2) = Floor.tiny/2*(1/(n:ℝ))^2 by ring).trans_le hd.double

end Impact.Ritter
open Set MeasureTheory Impact

theorem slippage_criterion (s : ℝ) :
    (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) →
      (∫ t in (0:ℝ)..1, v t) = 0 →
      0 ≤ (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
        (t - u) ^ (-(1:ℝ) / 4) *
        (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|)) ↔
    (∑' k : ℕ, (Accelerated.term k : ℝ)) ≤ s := by
  rw [Accelerated.exact_series.tsum_eq, ← Ritter.critical_eq]
  simpa only [Ritter.trip, Ritter.cost, Ritter.A, Ritter.B,
    triangle, and_imp] using Ritter.exact s

theorem slippage_error (k : ℕ) :
    let q := ((∑ i ∈ Finset.range (k+1), Accelerated.term i : ℚ) : ℝ)
    q ≤ (∑' k : ℕ, (Accelerated.term k : ℝ)) ∧ (∑' k : ℕ, (Accelerated.term k : ℝ)) ≤ q + 4/(8:ℝ)^k := by
  dsimp only
  rw [Rat.cast_sum, Accelerated.finite_sum, Accelerated.exact_series.tsum_eq]
  have ⟨hl,hu⟩ := Accelerated.tail k
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at hu
  constructor <;> linarith


theorem slippage_nonnegative (k : ℕ) : 0 ≤ Accelerated.term k := by
  exact_mod_cast Accelerated.term_nn k

theorem slippage_positive : (2192:ℝ) / 100000 < ∑' k, (Accelerated.term k : ℝ) := by
  exact Illustration.lower.trans_eq Accelerated.exact_series.tsum_eq.symm

theorem slippage_error_two_sided (k : ℕ) :
    let q := ((∑ i ∈ Finset.range (k+1), Accelerated.term i : ℚ) : ℝ)
    let gap := (∑' k : ℕ, (Accelerated.term k : ℝ)) - q
    (1/10^680:ℝ)^3/(2*(4^(k+19))^2) ≤ gap ∧ gap ≤ 4/(8:ℝ)^k := by
  dsimp only
  rw [Rat.cast_sum, Accelerated.finite_sum, Accelerated.exact_series.tsum_eq]
  have he := (Accelerated.tail k).2
  rw [div_pow,one_pow,←mul_div_assoc,mul_one] at he
  exact ⟨Floor.series_gap k,he⟩

/-- The same slippage criterion with seventh-quarter decay on the equal grid. -/
theorem slippage_detail (s : ℝ) :
    (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) →
      (∫ t in (0:ℝ)..1, v t) = 0 →
      0 ≤ (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
        (t - u) ^ (-(1:ℝ) / 4) *
        (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|)) ↔
    (∑' k : ℕ, (Detail.term k : ℝ)) ≤ s := by
  rw [Detail.exact_series.tsum_eq,←Accelerated.exact_series.tsum_eq]
  exact slippage_criterion s

theorem slippage_pair (n : ℕ) (hn : 0 < n) :
    let s := ∑' k, (Detail.term k:ℝ)
    let q := Ritter.grid_threshold n hn
    let r := Net.table n (16*n^7) hn
    let c := (1/10^680:ℝ)^3/2
    c/(n:ℝ)^2 ≤ s-q ∧ s-q ≤ 4*10^33/(n:ℝ)^(7/4:ℝ) ∧
    0 ≤ q-r ∧ q-r ≤ 2/(n:ℝ)^2 ∧ s-r ≤ 5*10^33/(n:ℝ)^(7/4:ℝ) := by
  dsimp only
  rw [Detail.exact_series.tsum_eq,div_div]
  exact ⟨(Weave.grid_rates hn).1,(Weave.grid_rates hn).2,
    (Weave.both_rounding hn).1,(Weave.both_rounding hn).2,(Weave.table_rates hn).2⟩

