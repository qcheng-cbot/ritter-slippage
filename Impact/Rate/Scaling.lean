import Impact.Rate.Local
/-! The testing radius is inversely proportional to the number of
one-sided blocks, with constants fixed before that number is known. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def power (M : ℕ) := (M:ℝ) ^ (3/4:ℝ)
def localPrice (k y : ℝ) := (coeff*k/2)^2 * (y^2/8)
def firstCost (k : ℝ) := 13*(coeff^2*k)*16
def endCost (k d : ℝ) := 13*(coeff^2*k)*4*penalty d
def flawCost : ℝ := 26 * total

variable {M : ℕ} {k y d H ρ r a : ℝ} {I : Cell} {v : ℝ → ℝ}

theorem power_ge (hM : 0 < M) : 1 ≤ power M := by
  have h : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  exact Real.one_le_rpow h (by norm_num)

theorem power_pos (hM : 0 < M) : 0 < power M := lt_of_lt_of_le zero_lt_one (power_ge hM)

theorem scaling (hr : 0 < r) (hM : 0 < M) :
    (r/M)^(-3/4:ℝ) = r^(-3/4:ℝ)*power M := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [Real.div_rpow hr.le hm.le,show (-3/4:ℝ)= -(3/4) by norm_num,
    Real.rpow_neg hm.le,div_inv_eq_mul]
  rfl

theorem local_pos (hk : 0 < k) (hy : 0 < y) : 0 < localPrice k y := by
  have := coeff_pos
  unfold localPrice;positivity

theorem first_pos (hk : 0 < k) : 0 < firstCost k := by
  have := coeff_pos
  unfold firstCost;positivity

theorem flaw_nn : 0 ≤ flawCost := mul_nonneg (by norm_num) total_nonneg

theorem test_scaled (h : Snapshot I v k d y ρ H)
    (hm : Relax.Field 512 v) (hb : unit.mass v=0) (he : 0 ≤ excess v)
    (hi : Interior I H) (hl : 2*H ≤ I.len)
    (hk : 0 < k) (hy : 0 < y) (hr : 0 < r) (hrh : r ≤ H)
    (hz : 2048*r ≤ y*I.len) (hM : 0 < M) (hB : Bins.Blocks v M) :
    localPrice k y*I.len ≤ (firstCost k*r^(-3/4:ℝ))*(excess v*power M) +
      endCost k d*H^(1/4:ℝ) + flawCost*ρ*I.len := by
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (0:ℝ) < M := by exact_mod_cast hM
  have ha := div_pos hr h2
  have h3 : r/M ≤ H := (div_le_self hr.le h1).trans hrh
  have hs : ∀ t ∈ Icc (r/M) (2*(r/M)), level I y ≤ Moving.sq (avg (clipTo I v) t) := by
    intro t ht
    apply short_lower hm hB hi.inside hy h.full (ha.trans_le ht.1)
      (by linarith only [ht.2,h3,hl])
    have hx := mul_le_mul_of_nonneg_left ht.2 h2.le
    rw [mul_left_comm (M:ℝ) 2,mul_div_cancel₀ _ h2.ne'] at hx
    linarith only [hx,hz]
  have hx := test hm hb he hi ha h3 d hk (level_pos I hy).le hs h.small
  rw [scaling hr hM,level] at hx
  unfold localPrice firstCost endCost flawCost
  linarith only [hx,mul_le_mul_of_nonneg_left h.error total_nonneg]

end Impact.Rate

