import Impact.Horizon.Examples
import Impact.Horizon.Classifier
open Impact Horizon

-- This is the largest positive integral denominator that can use just
-- the two precomputed certificates. No large enumeration is launched.
#eval enclosure 1
#eval enclosure 4075
example : enclosure 4075 = (lower,upper) := no_search (by decide) le_rfl
example : (1:ℚ)/4076 < upper-lower := by decide +kernel

example : safe 1 1 (1/40) (1/40) := by
  apply (common zero_lt_one zero_lt_one _).2
  rw [unit_cut]
  have h := bounds.2
  rw [upper] at h
  push_cast at h
  linarith only [h]

example : ¬safe 1 1 (2459461718255/100000000000000) (2459461718255/100000000000000) := by
  rw [common zero_lt_one zero_lt_one,unit_cut,not_le]
  have h := bounds.1
  rw [lower] at h
  push_cast at h
  linarith only [h]

example : safe 16 1 (1/5) (1/5) ∧ ¬safe 16 1 (19/100) (19/100) := by
  rw [common (by norm_num) zero_lt_one,common (by norm_num) zero_lt_one,not_le]
  have h := high_low (by norm_num : (0:ℝ) < 16) zero_lt_one
  rw [Series.pow_34, lower,upper] at h
  push_cast at h
  constructor <;> linarith only [h.1,h.2]

-- A sign check for the horizon exponent and the open endpoint.
example : 0 ∈ values 1 1 (245/10000) (245/10000) ∧
    0 ∉ values 1 1 (1/40) (1/40) := by
  have h := bounds
  rw [lower,upper] at h
  push_cast at h
  have l := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 2459461718255046/100000000000000000)
    (by linarith only [h.1] : 0 ≤ Ritter.critical)).2 h.1
  have u := (sq_le_sq₀ (by linarith only [h.1] : 0 ≤ Ritter.critical)
    (by norm_num : (0:ℝ) ≤ 2484/100000)).2 h.2
  rw [ray _ (by norm_num),ray _ (by norm_num),Set.mem_Ioi,Set.mem_Ioi,not_lt]
  constructor <;> linarith only [l,u]

#eval classify 1 1 1 (245/10000) (245/10000)
#eval classify 1 1 1 (248/10000) (248/10000)
#eval classify 1 1 1 (1/40) (1/40)
#eval classify 16 1 1 (1/5) (1/5)
#eval classify 0 1 1 1 1

example : classify 1 1 1 lower lower = .negative := by decide +kernel
example : classify 1 1 1 upper upper = .safe := by decide +kernel
example : classify 1 1 1 (248/10000) (248/10000) = .unresolved := by decide +kernel
example : classify 3 2 1 (1/10) (1/100) = .negative := by decide +kernel
example : classify 1 1 1 1 (-1) = .negative := by decide +kernel
example : classify 1 1 1 0 0 = .invalid := by decide +kernel
example : classify 1 1 0 1 1 = .invalid := by decide +kernel
example : classify 1 (-1) 1 1 1 = .invalid := by decide +kernel
example : classify 0 1 1 1 1 = .invalid := by decide +kernel

example : safe ((16:ℚ):ℝ) (((1:ℚ):ℝ) * Real.sqrt ((1:ℚ):ℝ))
    ((1/5:ℚ):ℝ) ((1/5:ℚ):ℝ) := protect (by decide +kernel)
example : ∃ v, roundTrip ((1:ℚ):ℝ) v ∧
    total ((1:ℚ):ℝ) (((1:ℚ):ℝ) * Real.sqrt ((1:ℚ):ℝ)) (lower:ℝ) (lower:ℝ) v < 0 :=
  detect (by decide +kernel)

