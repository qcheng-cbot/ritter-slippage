import Impact.Horizon.Answer

/-!
# Signed decimal corrections and exact charges on a fee grid

This independent appendix imports the established rational enclosure
and the precision algorithm. It adds no numerical search or extra
assumptions. An ideal computation of a correction beyond the first
three places is still very expensive.

OpenAI Codex generated the mathematics, code and text. For human review.
-/

open Filter Topology Set MeasureTheory
namespace Impact.Decimal
open Ritter Horizon

/-- Round the midpoint to the nearest integer in units of 1 / N. -/
def nearest (N : ℕ) (p : ℚ × ℚ) : ℤ :=
  ⌊(N:ℚ) * ((p.1+p.2)/2) + 1/2⌋

theorem nearest_bound {N : ℕ} (hN : 0 < N) {x : ℝ} {p : ℚ × ℚ}
    (hp : Accuracy.Bracket p x (16*N)) :
    |(nearest N p:ℝ) - (N:ℝ)*x| ≤ 17/32 := by
  obtain ⟨ha,hb,hw⟩ := hp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have w : (p.2:ℝ) - p.1 ≤ 1 / (16*(N:ℝ)) := by
    have hh : ((p.2 - p.1 : ℚ):ℝ) ≤ ((1 / ((16*N:ℕ):ℚ) : ℚ):ℝ) :=
      Rat.cast_le.mpr hw
    push_cast at hh
    exact hh
  have ww := (le_div_iff₀ (by positivity : (0:ℝ) < 16*N)).mp w
  let u := (N:ℚ) * ((p.1+p.2)/2) + 1/2
  have small : (nearest N p:ℝ) ≤ (u:ℝ) := by
    exact_mod_cast Int.floor_le u
  have large : (u:ℝ) < (nearest N p:ℝ) + 1 := by
    exact_mod_cast Int.lt_floor_add_one u
  dsimp [u] at small large
  push_cast at small large
  have a := mul_le_mul_of_nonneg_left ha hN'.le
  have b := mul_le_mul_of_nonneg_left hb hN'.le
  rw [abs_le]
  constructor <;> linarith only [a,b,ww,small,large]

/-- The zeroth tickIndex is already certified by the two original bounds. -/
def scale (n : ℕ) : ℕ := 10^(n+3)

def tickIndex (n : ℕ) : ℤ :=
  if n = 0 then 25 else nearest (scale n) (enclosure (16*scale n))

def correction (n : ℕ) : ℤ := tickIndex (n+1)-10*tickIndex n

theorem prefix_zero : tickIndex 0 = 25 := rfl

theorem prefix_bound (n : ℕ) :
    |(tickIndex n:ℝ) - 10^(n+3)*critical| ≤ 17/32 := by
  by_cases hn : n = 0
  · subst n
    have h := Horizon.bounds
    unfold Horizon.lower Horizon.upper at h
    push_cast at h
    rw [prefix_zero,abs_le]
    norm_num
    constructor <;> linarith only [h.1,h.2]
  · have h : 0 < scale n := by unfold scale; positivity
    have b := nearest_bound h (Horizon.digits _ (by positivity : 0 < 16*scale n))
    rw [tickIndex,if_neg hn]
    simpa only [scale,Nat.cast_pow,Nat.cast_ofNat] using b

theorem correction_bound (n : ℕ) : -5 ≤ correction n ∧ correction n ≤ 5 := by
  have h := abs_le.mp (prefix_bound n)
  have k := abs_le.mp (prefix_bound (n+1))
  rw [show n+1+3 = n+3+1 by omega,pow_succ] at k
  have c : (-6:ℝ) < (correction n:ℝ) ∧ (correction n:ℝ) < 6 := by
    rw [correction]
    push_cast
    constructor <;> linarith only [h.1,h.2,k.1,k.2]
  have d : (-6:ℤ) < correction n ∧ correction n < 6 := by exact_mod_cast c
  omega

theorem first_correction :
    correction 0 = -4 ∨ correction 0 = -3 ∨ correction 0 = -2 := by
  have h := Horizon.bounds
  unfold Horizon.lower Horizon.upper at h
  push_cast at h
  have k := abs_le.mp (prefix_bound 1)
  have c : (245:ℝ) < (tickIndex 1:ℝ) ∧ (tickIndex 1:ℝ) < 249 := by
    constructor <;> linarith only [h.1,h.2,k.1,k.2]
  have d : 245 < tickIndex 1 ∧ tickIndex 1 < 249 := by exact_mod_cast c
  rw [correction,prefix_zero,show (0:ℕ)+1 = 1 by rfl]
  omega

noncomputable section

def approximation (n : ℕ) : ℝ := (tickIndex n:ℝ)/10^(n+3)
def part (n : ℕ) : ℝ := (correction n:ℝ)/10^(n+4)

theorem precision (n : ℕ) :
    |approximation n - critical| ≤ (17/32)/10^(n+3) := by
  rw [approximation,div_sub' (by positivity : (10:ℝ)^(n+3) ≠ 0),abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 10^(n+3))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact prefix_bound n

theorem step (n : ℕ) : part n = approximation (n+1) - approximation n := by
  unfold part approximation
  rw [correction, show n+1+3 = n+4 by omega,
    show n+4 = (n+3)+1 by omega,pow_succ]
  push_cast
  field_simp

theorem partial_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, part i) = approximation n - 25/1000 := by
  simp only [step,Finset.sum_range_sub]
  rw [show approximation 0 = 25/1000 by rw [approximation,prefix_zero];norm_num]

theorem tail (n : ℕ) :
    |25/1000 + (∑ i ∈ Finset.range n, part i) - critical| ≤ (17/32)/10^(n+3) := by
  rw [partial_sum,show 25/1000 + (approximation n - 25/1000) = approximation n by ring]
  exact precision n

theorem tends : Tendsto approximation atTop (𝓝 critical) := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/10:ℝ)) (by norm_num) (by norm_num)
  have hh : Tendsto (fun n : ℕ => (17/32:ℝ)/10^(n+3)) atTop (𝓝 0) := by
    have h := lim.const_mul ((17/32:ℝ)/1000)
    simp only [mul_zero] at h
    convert h using 1
    ext n
    rw [pow_add,div_pow,one_pow]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) precision hh

theorem expansion : HasSum part (critical-25/1000) := by
  have hg := (summable_geometric_of_lt_one (r:=(1/10:ℝ)) (by norm_num) (by norm_num)).mul_left (5/10000)
  have hn : Summable (fun i => ‖part i‖) := by
    refine Summable.of_norm_bounded hg (fun i => ?_)
    have h : |(correction i:ℝ)| ≤ 5 := by
      rw [abs_le]
      exact_mod_cast correction_bound i
    rw [norm_norm,Real.norm_eq_abs,part,abs_div,
      abs_of_pos (by positivity : (0:ℝ)<10^(i+4))]
    apply (div_le_div_of_nonneg_right h (by positivity : (0:ℝ)≤10^(i+4))).trans
    rw [pow_add,div_pow,one_pow]
    exact le_of_eq (by ring)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hn]
  simp only [partial_sum]
  exact tends.sub_const _

theorem value : critical = 25/1000 + ∑' i, part i := by
  rw [expansion.tsum_eq]
  ring

theorem signed_criterion (s : ℝ) :
    (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) →
      (∫ t in (0:ℝ)..1, v t) = 0 →
      0 ≤ (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
        (t-u) ^ (-(1:ℝ)/4) *
        (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|)) ↔
      25/1000 + ∑' i, (correction i:ℝ)/10^(i+4) ≤ s := by
  change _ ↔ 25/1000 + ∑' i, part i ≤ s
  rw [←value]
  exact Horizon.answer.1 s

/-- The immediately neighboring prices are strictly on opposite sides. -/
theorem neighboring (n : ℕ) :
    ((tickIndex n:ℝ)-1)/10^(n+3) < critical ∧
      critical < ((tickIndex n:ℝ)+1)/10^(n+3) := by
  have p : 0 < (10:ℝ)^(n+3) := by positivity
  have h := abs_le.mp (prefix_bound n)
  rw [div_lt_iff₀ p,lt_div_iff₀ p]
  constructor <;> linarith only [h.1,h.2]

/-- The exact minimum for a common price quoted in units of 1/2000. -/
theorem tick (k : ℤ) :
    (∀ v, trip v → 0 ≤ cost v ((k:ℝ)/2000)) ↔ 50 ≤ k := by
  rw [Ritter.exact]
  have h := Horizon.bounds
  unfold Horizon.lower Horizon.upper at h
  push_cast at h
  constructor
  · intro hk
    have b : (49:ℝ) < k := by linarith only [hk,h.1]
    have : (49:ℤ) < k := by exact_mod_cast b
    omega
  · intro hk
    have : (50:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this,h.2]

#print axioms signed_criterion
#print axioms tail
#print axioms correction_bound
#print axioms first_correction
#print axioms neighboring
#print axioms tick
end
end Impact.Decimal
