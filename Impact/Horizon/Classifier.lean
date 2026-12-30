import Impact.Horizon.Answer

/-!
A rational classifier for the two certified comparisons at general horizons.
The variable a is the coefficient in a * sqrt(ref) * R(v).  The reaction
kernel is exactly the same function of time for every horizon.
-/
namespace Impact.Horizon

inductive Verdict
  | negative
  | unresolved
  | safe
  | invalid
  deriving Repr, DecidableEq

def classify (T a ref η σ : ℚ) : Verdict :=
  if T ≤ 0 ∨ a ≤ 0 ∨ ref ≤ 0 ∨ η ≤ 0 then .invalid
  else if σ ≤ 0 then .negative
  else
    let m := a^4 * ref^2 * T^3
    let c := (η*σ)^2
    if c ≤ m*lower^4 then .negative
    else if m*upper^4 ≤ c then .safe
    else .unresolved

theorem criterion {T a ref η σ : ℝ} (ht : 0 < T) (ha : 0 < a) (hu : 0 < ref)
    (he : 0 < η) (hs : 0 ≤ σ) :
    safe T (a * Real.sqrt ref) η σ ↔ a^4 * ref^2 * T^3 * Ritter.critical^4 ≤ (η*σ)^2 := by
  rw [test ht (mul_pos ha (Real.sqrt_pos.2 hu)) he,cutoff_sq ht]
  have hx : (T^(3/2:ℝ))^2 = T^3 := by
    rw [← Real.rpow_mul_natCast ht.le _ 2,show (3/2:ℝ)*(2:ℕ) = (↑(3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  have hw : (T^(3/2:ℝ) * (a * Real.sqrt ref * threshold)^2)^2 =
      a^4 * ref^2 * T^3 * Ritter.critical^4 := by
    rw [Ritter.critical_eq,mul_pow,hx,mul_pow (a * _) _ 2,mul_pow a _ 2,Real.sq_sqrt hu.le]
    ring
  rw [← hw,sq_le_sq₀ (by positivity) (mul_nonneg he.le hs)]

theorem protect {T a ref η σ : ℚ} (h : classify T a ref η σ = .safe) :
    safe T (a * Real.sqrt ref) η σ := by
  unfold classify at h
  split at h
  · contradiction
  next ht =>
    push Not at ht
    obtain ⟨ht,ha,hu,he⟩ := ht
    split at h
    · contradiction
    next hs =>
      push Not at hs
      dsimp only at h
      split at h
      · contradiction
      next =>
        split at h
        next hold =>
          have t : (0:ℝ) < T := by exact_mod_cast ht
          have a0 : (0:ℝ) < a := by exact_mod_cast ha
          have u0 : (0:ℝ) < ref := by exact_mod_cast hu
          have e : (0:ℝ) < η := by exact_mod_cast he
          have s : (0:ℝ) < σ := by exact_mod_cast hs
          apply (criterion t a0 u0 e s.le).2
          have hc : 0 ≤ Ritter.critical := Ritter.critical_eq.symm ▸ threshold_nn
          apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc bounds.2 4)
            (by positivity))
          exact_mod_cast hold
        · contradiction

theorem detect {T a ref η σ : ℚ} (h : classify T a ref η σ = .negative) :
    ∃ v, roundTrip T v ∧ total T (a * Real.sqrt ref) η σ v < 0 := by
  unfold classify at h
  split at h
  · contradiction
  next ht =>
    push Not at ht
    obtain ⟨ht,ha,hu,he⟩ := ht
    have t : (0:ℝ) < T := by exact_mod_cast ht
    have a0 : (0:ℝ) < a := by exact_mod_cast ha
    have u0 : (0:ℝ) < ref := by exact_mod_cast hu
    have e : (0:ℝ) < η := by exact_mod_cast he
    have k := mul_pos a0 (Real.sqrt_pos.2 u0)
    split at h
    next hs =>
      apply (profitable t k e σ).2
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos e.le
        (by exact_mod_cast hs)) (pow_pos (cutoff_pos t k) _)
    next hs =>
      push Not at hs
      have s : (0:ℝ) < σ := by exact_mod_cast hs
      dsimp only at h
      split at h
      next hold =>
        have hl : (0:ℝ) ≤ lower := by rw [lower];norm_num
        have dh : (η*(σ:ℝ))^2 <
            (a:ℝ)^4 * (ref:ℝ)^2 * (T:ℝ)^3 * Ritter.critical^4 := by
          apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left
            (pow_lt_pow_left₀ bounds.1 hl (by decide : (4:ℕ) ≠ 0)) (by positivity))
          exact_mod_cast hold
        have hy := mt (criterion t a0 u0 e s.le).1 dh.not_ge
        unfold safe at hy
        push Not at hy
        exact hy
      next => split at h <;> contradiction

end Impact.Horizon
