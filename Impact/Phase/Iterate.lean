import Impact.Phase.Doubling
/-! A one-sided estimate with exact exponents. The critical power in the
recursion is two, strictly above the exponent used in either application. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize
open Relax hiding cut reflect

variable {f p : ℝ → ℝ} {B : ℝ → ℝ → ℝ} {c r d D h α β A M : ℝ}

theorem iterate (hd : 0 < d) (_hM : 0 < M) (hA : 0 < A) (hp : 0 ≤ α) (hu : α < 2)
    (hs : ∀ h, 0 < h → h ≤ d → f h ≤ M)
    (hr : ∀ h, 0 < h → 2*h ≤ d → 4*f h - f (2*h) ≤ A*h^α) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, 0 < h → h ≤ d → f h ≤ C*h^α := by
  have hq : 0 < 4-(2:ℝ)^α := by
    have he := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hu
    rw [Real.rpow_two] at he;linarith only [he]
  let C := max (M/(d/2)^α) (A/(4-(2:ℝ)^α))
  have hC : 0 < C := lt_max_of_lt_right (div_pos hA hq)
  have h0 : M ≤ C*(d/2)^α := (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have h1 : A ≤ C*(4-(2:ℝ)^α) := (div_le_iff₀ hq).mp (le_max_right _ _)
  have init (h : ℝ) (hh : 0 < h) (hw : h ≤ d) (ht : d ≤ 2*h) : f h ≤ C*h^α :=
    (hs h hh hw).trans (h0.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (half_pos hd).le (by linarith) hp) hC.le))
  have hi (n : ℕ) (h : ℝ) (hh : 0 < h) (hw : h ≤ d) (ht : d ≤ (2:ℝ)^n*h) :
      f h ≤ C*h^α := by
    induction n generalizing h with
    | zero =>
      rw [pow_zero,one_mul] at ht
      exact init h hh hw (by linarith)
    | succ n ih =>
      rcases le_total d (2*h) with he|he
      · exact init h hh hw he
      rw [pow_succ,mul_assoc] at ht
      have h2 := ih (2*h) (by positivity) he ht
      rw [Real.mul_rpow (by norm_num) hh.le] at h2
      linarith only [h2,hr h hh he,mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hh α).le]
  refine ⟨C,hC,fun h hh hw => ?_⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (d/h) (show (1:ℝ)<2 by norm_num)
  exact hi n h hh hw ((div_lt_iff₀ hh).mp hn).le

theorem prod_power {C : ℝ} (hc : 0 ≤ C) (hh : 0 < h)
    (hb : count p c r h ≤ A*h^β) :
    C*h^(3/2:ℝ)*count p c r h ≤ C*A*h^(3/2+β) := by
  refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ C*h^(3/2:ℝ) by positivity)).trans_eq ?_
  rw [Real.rpow_add hh];ring

theorem Control.loss_small (s : Control p c r D B) (hd : 0 < d) (hd1 : d ≤ 1) (hd2 : d ≤ r/8)
    (hb : 0 ≤ β) (hu : β < 1/2) (ha : 0 < A)
    (hs : ∀ h : ℝ, 0 < h → h ≤ d → count p c r h ≤ A*h^β) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, 0 < h → h ≤ d → loss p B h ≤ C*h^(3/2+β) := by
  have hp := s.pos
  apply iterate hd (show 0 < 2*D by positivity) (show 0 < 2*D*A by positivity)
    (by positivity) (by linarith)
  · intro h hh hh'
    exact (le_abs_self _).trans (s.uniform hh (by linarith) (hh'.trans hd1))
  intro h hh hh'
  have he := s.double hh (by linarith) (hh'.trans hd1)
  apply le_trans _ (prod_power (by positivity : 0 ≤ 2*D) hh (hs _ hh (by linarith)))
  linarith only [(abs_le.mp he).1]

end Impact.Phase

