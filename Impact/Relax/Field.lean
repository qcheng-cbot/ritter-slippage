import Impact.Relax.Hull
import Impact.Relax.Trace
/-! Bounded measurable schedules of mixtures. All assertions about
measurability refer to the four real control fields individually. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax


structure Field (C : ℝ) (x : ℝ → ℝ) : Prop where
  meas : Measurable x
  bound : ∀ t, |x t| ≤ C

namespace Field

variable {C D : ℝ} {x y : ℝ → ℝ}

theorem nn (h : Field C x) : 0 ≤ C := (abs_nonneg _).trans (h.bound 0)

theorem ig (h : Field C x) : IntegrableOn x unit.dom :=
  (integrable_const (μ:=μ) C).mono' h.meas.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs];exact h.bound t)

theorem times (hx : Field C x) (hy : Field D y) :
    Field (C*D) (fun t => x t*y t) :=
  ⟨hx.meas.mul hy.meas,fun t => by
    rw [abs_mul]
    exact mul_le_mul (hx.bound t) (hy.bound t) (abs_nonneg _) hx.nn⟩

theorem power (h : Field C x) (n : ℕ) : Field (C^n) (fun t => x t^n) :=
  ⟨h.meas.pow_const _,fun t => by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (h.bound t) _⟩

theorem add (hx : Field C x) (hy : Field D y) :
    Field (C+D) (fun t => x t+y t) :=
  ⟨hx.meas.add hy.meas,fun t => (abs_add_le _ _).trans (add_le_add (hx.bound t) (hy.bound t))⟩

theorem sub (hx : Field C x) (hy : Field D y) :
    Field (C+D) (fun t => x t-y t) :=
  ⟨hx.meas.sub hy.meas,fun t => (abs_sub _ _).trans (add_le_add (hx.bound t) (hy.bound t))⟩

end Field

structure Lane (M : ℝ) (v : ℝ → Side) : Prop where
  measZ : Measurable (fun t => (v t).z)
  measD : Measurable (fun t => (v t).d)
  cap : ∀ t, (v t).z ≤ M
  time : ∀ t, (v t).d ≤ 1

namespace Lane
variable {M : ℝ} {v : ℝ → Side}
theorem level (h : Lane M v) : Field M (fun t => (v t).z) :=
  ⟨h.measZ,fun t => (abs_of_nonneg (v t).zn).trans_le (h.cap t)⟩

theorem share (h : Lane M v) : Field 1 (fun t => (v t).d) :=
  ⟨h.measD,fun t => (abs_of_nonneg (v t).dn).trans_le (h.time t)⟩

theorem q (h : Lane M v) : Field (1*M) (fun t => (v t).q) := h.share.times h.level

theorem p (h : Lane M v) : Field (1*M^2) (fun t => (v t).p) := h.share.times (h.level.power 2)

theorem e (h : Lane M v) : Field (1*M^4) (fun t => (v t).e) := h.share.times (h.level.power 4)

end Lane

def X (m : ℝ → Mix) (t : ℝ) := (m t).x
def Z (m : ℝ → Mix) (t : ℝ) := (m t).z
def square (m : ℝ → Mix) (t : ℝ) := (m t).a
def volumeRate (m : ℝ → Mix) (t : ℝ) := (m t).b
def I (m : ℝ → Mix) := form unit unit (X m) (Z m)
def A (m : ℝ → Mix) := unit.mass (square m)
def B (m : ℝ → Mix) := unit.mass (volumeRate m)

structure Schedule (M : ℝ) (m : ℝ → Mix) : Prop where
  buy : Lane M (fun t => (m t).buy)
  sell : Lane M (fun t => (m t).sell)
  balanced : unit.mass (X m) = 0

namespace Schedule
variable {M : ℝ} {m : ℝ → Mix}

theorem x (h : Schedule M m) : Field (1*M^2+1*M^2) (X m) := h.buy.p.sub h.sell.p
theorem z (h : Schedule M m) : Field (1*M+1*M) (Z m) := h.buy.q.sub h.sell.q
theorem a (h : Schedule M m) : Field (1*M^4+1*M^4) (square m) := h.buy.e.add h.sell.e
theorem b (h : Schedule M m) : Field (1*M^2+1*M^2) (volumeRate m) := h.buy.p.add h.sell.p

end Schedule
end Impact.Relax
