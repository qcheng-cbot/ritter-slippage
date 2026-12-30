import Impact.Moving.Weighted
/-! Subtracting a constant from a frozen field gives an order-one bound
on its potential difference. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

open Strict

def Drift (v : ℝ → ℝ) (x h D : ℝ) : Prop :=
  ∃ a : ℝ, |a| ≤ D ∧ ∀ᵐ u : ℝ, |v u-a| ≤ D*(Real.sqrt |u-x| + Real.sqrt h)

def allowance (d D : ℝ) := D*(10+G d)
variable {v f g : ℝ → ℝ} {w t d h D : ℝ}

theorem future_sub (hf : Nice f) (hg : Nice g) (u : ℝ) :
    future (fun t => f t-g t) u = future f u - future g u := by
  simp only [future,mul_sub]
  exact integral_sub (mult_ig (G_intR unit u) hf) (mult_ig (G_intR unit u) hg)

theorem future_const (a : ℝ) (ht : 0 ≤ t) :
    future (fun _ => a) t = F (1-t)*a := by
  have he : unit.mass (fun u => G (u-t)) = F (1-t) := by
    rw [col]
    change F (1-t)-F (0-t) = _
    rw [F_zero (sub_nonpos.mpr ht),sub_zero]
  rw [future,←he];exact integral_mul_const _ _

theorem future_residual (hv : Nice v) (ht : 0 ≤ t) (h : t ≤ w) (hw : w ≤ 1) (hD : 0 < D)
    (hu : ∀ᵐ u : ℝ, |v u| ≤ D*(Real.sqrt |u-w| + Real.sqrt (w-t))) :
    |future v t - future v w| ≤ D * (10 * (w-t)) := by
  have hi : Integrable (fun u => G (u-t)-G (u-w)) μ := (G_intR _ _).sub (G_intR _ _)
  have hj : Integrable (fun u => (w-t)*third (u-w) +
      (2*Real.sqrt (w-t))*|G (u-t)-G (u-w)|) μ :=
    ((third_ig w).const_mul _).add (hi.abs.const_mul _)
  rw [delta_eq hv]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted_integral ht h hw) hD.le)
  rw [←Cell.mass_mul]
  apply integral_mono_ae (mult_ig hi hv).abs (hj.const_mul _)
  filter_upwards [ae_restrict_of_ae hu] with u hh
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (weighted_pair h u) hD.le)

theorem Drift.future (hv : Nice v) (ht : 0 ≤ t) (h : t ≤ w) (hd : 0 < d) (hw : d ≤ 1-w)
    (hD : 0 < D) (he : Drift v w (w-t) D) :
    |Strict.future v w - Strict.future v t| ≤ allowance d D * (w-t) := by
  obtain ⟨a,ha,hu⟩ := he
  have hh := future_residual (hv.sub (Nice.const a)) ht h (by linarith) hD hu
  rw [future_sub hv (Nice.const _),future_sub hv (Nice.const _),
    future_const a ht,future_const a (ht.trans h)] at hh
  have hm : 1-w ≤ 1-t := sub_le_sub_left h _
  have hl := F_far hd hw hm
  rw [sub_sub_sub_cancel_left] at hl
  have hz := F_mono hm
  have hx := mul_le_mul ha hl (sub_nonneg.mpr hz) hD.le
  rw [←abs_of_nonneg (sub_nonneg.mpr hz),←abs_mul] at hx
  unfold allowance
  rw [abs_le] at hh hx ⊢
  constructor <;> linarith only [hh.1,hh.2,hx.1,hx.2]

theorem Drift.reflect (he : Drift v t h D) : Drift (flipTime v) (1-t) h D := by
  obtain ⟨a,ha,hu⟩ := he
  refine ⟨a,ha,?_⟩
  filter_upwards [(volume.measurePreserving_sub_left (1:ℝ)).quasiMeasurePreserving.ae hu] with u hx
  rw [show 1-u-t = (1-t)-u by ring,abs_sub_comm (1-t) u] at hx
  exact hx

theorem Drift.past (hv : Nice v) (hw : w ≤ 1) (h : t ≤ w) (hd : 0 < d) (ht : d ≤ t)
    (hD : 0 < D) (he : Drift v t (w-t) D) :
    |Strict.past v w - Strict.past v t| ≤ allowance d D * (w-t) := by
  have hh : 1-t-(1-w) = w-t := by ring
  have he' := he.reflect
  rw [←hh] at he'
  rw [Moving.reflect,Moving.reflect,abs_sub_comm,←hh]
  exact he'.future (refl_nice hv) (sub_nonneg.mpr hw) (sub_le_sub_left h _) hd (by linarith) hD

end Impact.Moving
