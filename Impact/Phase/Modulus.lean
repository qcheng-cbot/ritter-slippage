import Impact.Phase.Power
/-! The first localization provides a 3/8 modulus for the L¹ translation.
With this input the second gives a power above one in the squared L² norm. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {f p : ℝ → ℝ} {B : ℝ → ℝ → ℝ} {c r d A D h : ℝ}

theorem square_ig (hf : Held f) : Integrable (fun t => (f t)^2) :=
  Held.ig ⟨hf.nice.power _,fun t ht => by rw [hf.off t ht];norm_num⟩

theorem cauchy (hf : Held f) (I : Cell) :
    (I.mass (fun t => |f t|))^2 ≤ I.len*Moving.sq f := by
  let x := I.mass (fun t => |f t|)/I.len
  have hx : I.mass (fun t => |f t|) = I.len*x := (mul_div_cancel₀ _ I.pos.ne').symm
  have hi : IntegrableOn (fun t => |f t|) I.dom := hf.ig.abs.integrableOn
  have hj := I.intg (continuous_const (y:=x^2))
  have he : I.mass (fun t => 2*x*|f t|-x^2) ≤ Moving.sq f := by
    refine (integral_mono ((hi.const_mul _).sub hj) (square_ig hf).integrableOn ?_).trans ?_
    · intro t
      simp only [Pi.sub_apply];nlinarith only [sq_nonneg (|f t|-x),sq_abs (f t)]
    exact setIntegral_le_integral (square_ig hf) (Eventually.of_forall fun t => sq_nonneg _)
  have hs : I.mass (fun t => 2*x*|f t|-x^2) =
      2*x*I.mass (fun t => |f t|) - I.len*x^2 := by
    rw [←I.mass_mul,←I.mass_const];exact integral_sub (hi.const_mul _) hj
  rw [hs,hx] at he
  rw [hx]
  linarith only [mul_le_mul_of_nonneg_left he I.pos.le]

theorem initial (hp : Relax.Field 1 p) (c r h : ℝ) :
    count p c r h ≤ 2*h^(0:ℝ) := by
  rw [Real.rpow_zero,mul_one]
  have hi : unit.mass (fun _ => (2:ℝ)) = 2 := by rw [Cell.mass_const,unit_len,one_mul]
  apply le_trans _ hi.le
  apply integral_mono (changes_nice hp c r h).ig (Nice.const _).ig
  intro t
  by_cases ht : t ∈ win c r
  · rw [changes,indicator_of_mem ht];exact (diff_field hp h).bound _
  rw [changes,indicator_of_notMem ht];norm_num

theorem Control.center (s : Control p c r D B) (hh : 0 < h) (hu : h ≤ r/8) :
    (count p c (r/8) h)^2 ≤ Moving.sq (diff (localize p c r) h) := by
  have hf := s.step hh hu
  have hi : count p c (r/8) h ≤ unit.mass (fun t => |diff (localize p c r) h t|) := by
    apply integral_mono (changes_nice s.val c (r/8) h).ig hf.nice.ig.abs
    intro t
    by_cases ht : t ∈ win c (r/8)
    · obtain ⟨h1,h2⟩ := cut_center s.radius ht hh.le hu
      rw [changes,indicator_of_mem ht]
      simp only [diff,localize,h1,h2,one_mul,le_refl]
    rw [changes,indicator_of_notMem ht];apply abs_nonneg
  have he := cauchy hf unit
  rw [unit_len,one_mul] at he
  exact (pow_le_pow_left₀ (integral_nonneg (changes_nn _ _ _ _)) hi 2).trans he

def length (r : ℝ) := min 1 (r/8)
theorem length_pos (hr : 0 < r) : 0 < length r := by unfold length;positivity
theorem length_one (r : ℝ) : length r ≤ 1 := min_le_left _ _
theorem length_le (r : ℝ) : length r ≤ r/8 := min_le_right _ _

theorem Control.first (s : Control p c r D B) :
    ∃ A : ℝ, 0 < A ∧ ∀ h : ℝ, 0 < h → h ≤ length r →
      count p c (r/8) h ≤ A*h^(3/8:ℝ) := by
  obtain ⟨C,hc,he⟩ := s.gain (length_pos s.radius) (length_one _) (length_le _) le_rfl
    (by norm_num) (by norm_num : (0:ℝ)<2) (fun h _ _ => initial s.val c r h)
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hc,fun h hh hu => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  refine ((s.center hh (hu.trans (length_le _))).trans (he _ hh hu)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hc.le,←Real.rpow_mul_natCast hh.le]
  norm_num

structure Strong (f : ℝ → ℝ) (d D : ℝ) : Prop where
  base : Held f
  size : 0 < d
  pos : 0 < D
  step : ∀ h, 0 < h → h ≤ d → Held (diff f h)
  bound : ∀ h, 0 < h → h ≤ d → Moving.sq (diff f h) ≤ D*h^(9/8:ℝ)

theorem twice {B' : ℝ → ℝ → ℝ} (s : Control p c r D B) (s' : Control p c (r/8) A B') :
    ∃ C, Strong (localize p c (r/8)) (length (r/8)) C := by
  obtain ⟨U,hU,hu⟩ := s.first
  have hi : length (r/8) ≤ length r := min_le_min le_rfl (by linarith [s.radius])
  obtain ⟨C,hc,he⟩ := s'.gain (length_pos s'.radius) (length_one _) (length_le _)
    (by norm_num : (0:ℝ)≤3/8) (by norm_num) hU (fun h hh h' => hu _ hh (h'.trans hi))
  exact ⟨C,s'.core,length_pos s'.radius,hc,fun _ hh h' => s'.step hh (h'.trans (length_le _)),
    by rw [show (9/8:ℝ)=3/4+3/8 by norm_num];exact he⟩

end Impact.Phase

