import Impact.Moving.Flat
/-! Reflection exchanges the forward and backward fields. We record a
square-root modulus uniform over bounded measurable data. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

open Strict

def flipTime (v : ℝ → ℝ) (u : ℝ) := v (1-u)
variable {v : ℝ → ℝ} {t w h M x y : ℝ}

theorem refl_field (hv : Relax.Field M v) : Relax.Field M (flipTime v) :=
  ⟨hv.meas.comp (measurable_const.sub measurable_id),fun _ => hv.bound _⟩

theorem refl_nice (hv : Nice v) : Nice (flipTime v) := ⟨_,refl_field hv.choose_spec⟩

theorem refl_mass (v : ℝ → ℝ) : unit.mass (flipTime v) = unit.mass v := by
  unfold flipTime
  rw [Cell.mass_eq,Cell.mass_eq,intervalIntegral.integral_comp_sub_left]
  change (∫ t in (1:ℝ)-1..1-0, v t) = ∫ t in (0:ℝ)..1, v t
  rw [sub_self,sub_zero]

theorem reflect (v : ℝ → ℝ) (t : ℝ) : past v t = future (flipTime v) (1-t) := by
  rw [past,future,←refl_mass]
  apply unit.mass_congr
  intro u _
  simp only [flipTime,show t-(1-u)=u-(1-t) by ring]

theorem delta_eq (hv : Nice v) (t w : ℝ) :
    future v t - future v w = ∫ u, (G (u-t)-G (u-w))*v u ∂μ := by
  simp only [future,sub_mul]
  exact (integral_sub (mult_ig (G_intR unit t) hv) (mult_ig (G_intR unit w) hv)).symm

theorem simple_bound (hx : 0 ≤ x) (hu : x ≤ 1) :
    2 * F x ≤ 3 * Real.sqrt x := by
  rw [F,posPow_of_nonneg _ hx,Real.sqrt_eq_rpow]
  have he : x^(3/4:ℝ) ≤ x^(1/2:ℝ) := by
    rcases hx.eq_or_lt with e|e
    · subst x;norm_num
    · exact Real.rpow_le_rpow_of_exponent_ge e hu (by norm_num)
  linarith only [he,Real.rpow_nonneg hx (1/2:ℝ)]

theorem future_right (hv : Relax.Field M v) (ht : 0 ≤ t) (hw : w ≤ 1) (h : t ≤ w) :
    |future v t - future v w| ≤ 3*M*Real.sqrt (w-t) := by
  have hd : Nice v := ⟨_,hv⟩
  have hi : Integrable (fun u => G (u-t)-G (u-w)) μ := (G_intR _ _).sub (G_intR _ _)
  rw [delta_eq hd]
  apply abs_integral_le_integral_abs.trans
  trans unit.mass (fun u => M*|G (u-t)-G (u-w)|)
  · apply integral_mono (mult_ig hi hd).abs (hi.abs.const_mul _)
    intro u
    dsimp only
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hv.bound _) (abs_nonneg _)
  rw [Cell.mass_mul]
  have hu := (diff_kernel ht h hw).trans
    (simple_bound (sub_nonneg.mpr h) (by linarith))
  linarith only [mul_le_mul_of_nonneg_left hu hv.nn]

theorem future_mod (hv : Relax.Field M v) (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    |future v t - future v w| ≤ 3*M*Real.sqrt |w-t| := by
  rcases le_total t w with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact future_right hv ht.1 hw.2 h
  rw [abs_sub_comm,abs_sub_comm w t,abs_of_nonneg (sub_nonneg.mpr h)]
  exact future_right hv hw.1 ht.2 h

theorem past_mod (hv : Relax.Field M v) (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    |past v t - past v w| ≤ 3*M*Real.sqrt |w-t| := by
  rw [reflect,reflect,abs_sub_comm w t,show t-w = 1-w-(1-t) by ring]
  exact future_mod (refl_field hv)
    ⟨by linarith [ht.2],by linarith [ht.1]⟩ ⟨by linarith [hw.2],by linarith [hw.1]⟩

end Impact.Moving
