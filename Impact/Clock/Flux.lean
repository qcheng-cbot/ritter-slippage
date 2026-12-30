import Impact.Clock.Envelope
/-! The derivative exists at every cut, endpoints included. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice
open Moving

variable {c h M : ℝ} {m : ℝ → Mix}

def flux (m : ℝ → Mix) (c : ℝ) :=
  ∫ p, split c p * raw m p ∂rect unit unit

def sec (m : ℝ → Mix) (c h : ℝ) (p : ℝ × ℝ) :=
  h⁻¹ * (portion (c+h) p * raw m p - portion c p * raw m p)

theorem secant_bound (m : ℝ → Mix) {p : ℝ × ℝ} (hu : p.2 ≠ c) (hh : h ≠ 0) :
    ‖sec m c h p‖ ≤ |cover c p * (X m p.1 * Z m p.2)| := by
  obtain ⟨t,u⟩ := p
  change u ≠ c at hu
  rcases lt_or_ge u t with ht|ht
  · have hc := mul_nonneg (third_nn (t-u))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (radius_nn c u))
    simp only [sec,Real.norm_eq_abs,← sub_mul,abs_mul,abs_inv,raw,integrand,kern,
      abs_of_nonneg (G_nn _),cover,abs_of_nonneg hc]
    have hh' := abs_pos.mpr hh
    rw [inv_mul_le_iff₀ hh']
    linarith only [mul_le_mul_of_nonneg_right (small ht hu hh)
      (mul_nonneg (abs_nonneg (X m t)) (abs_nonneg (Z m u)))]
  · simp only [sec,portion,not_lt.mpr ht,if_false,zero_mul,sub_self,mul_zero,norm_zero]
    exact abs_nonneg _

theorem away (c : ℝ) : ∀ᵐ p ∂rect unit unit, p.1 ≠ c ∧ p.2 ≠ c := by
  have hc : ∀ᵐ t ∂μ, t ≠ c := by
    apply ae_restrict_of_ae
    rw [ae_iff];simp
  exact (Measure.quasiMeasurePreserving_fst.ae hc).and (Measure.quasiMeasurePreserving_snd.ae hc)

theorem torque_deriv (hm : Schedule M m) (c : ℝ) :
    HasDerivAt (torque m) (flux m c) c := by
  have hlim : Tendsto (fun h => ∫ p, sec m c h p ∂rect unit unit) (𝓝[≠] 0)
      (𝓝 (flux m c)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F:=fun h => sec m c h) (f:=fun p => split c p * raw m p)
      (fun p => |cover c p * (X m p.1 * Z m p.2)|) ?_ ?_
      (hm.x.ig_rect hm.z _ _ (cover_ig c)).abs ?_
    · exact Eventually.of_forall (fun h => (((torque_ig hm (c+h)).sub
        (torque_ig hm c)).const_mul h⁻¹).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [away c] with p hp
      exact secant_bound m hp.2 hh
    filter_upwards [away c] with p hp
    have hh := ((direction hp.1 hp.2).mul_const (raw m p)).tendsto_slope_zero
    exact hh
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply hlim.congr'
  filter_upwards with h
  rw [torque,torque,smul_eq_mul,←integral_sub (torque_ig hm (c+h)) (torque_ig hm c),
    ← integral_const_mul]
  rfl

theorem left (m : ℝ → Mix) : flux m 0 = 0 := by
  apply integral_eq_zero_of_ae
  have hu : ∀ᵐ p ∂rect unit unit, p.2 ∈ unit.dom :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem unit.meas)
  filter_upwards [hu] with p hp
  simp [split,not_lt.mpr (show 0 ≤ p.2 from hp.1.le)]

theorem right (m : ℝ → Mix) : flux m 1 = 0 := by
  apply integral_eq_zero_of_ae
  have ht : ∀ᵐ p ∂rect unit unit, p.1 ∈ unit.dom :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem unit.meas)
  filter_upwards [ht] with p hp
  simp [split,not_lt.mpr (show p.1 ≤ 1 from hp.2)]

end Impact.Clock
