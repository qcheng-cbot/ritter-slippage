import Impact.Phase.Coefficients
import Impact.Phase.Bend
/-! A frozen linear combination that removes the possible jumps of the
time share. The representation hypothesis is used only at points with
nonzero cutoff, so there are no boundary assumptions on the schedule. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize
open Relax hiding cut reflect

structure Local (p v a b : ℝ → ℝ) (c r l M K V : ℝ) : Prop where
  p1 : Relax.Field 1 p
  val : Relax.Field V v
  plus : Band a l M K
  minus : Band b l M K
  radius : 0 < r
  repr : ∀ᵐ u : ℝ, cut c r u ≠ 0 → v u = blend (p u) (a u) (b u)

def lock (p v a b : ℝ → ℝ) (c r t u : ℝ) :=
  cut c r t * localize p c r u - coeff a b c r t * v u
def lockBound (r l M K V : ℝ) := M/l + (3*K+taper r*(V+M))/l
variable {p v a b : ℝ → ℝ} {c r K l M V t u : ℝ}

theorem locField (hp : Relax.Field 1 p) (c r : ℝ) : Relax.Field 1 (localize p c r) := by
  refine ⟨(cut_nice c r).meas.mul hp.meas,fun t => ?_⟩
  rw [localize,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hp.bound _)).trans (cut_abs _ _ _)

theorem Local.nice (h : Local p v a b c r l M K V) (t : ℝ) : Nice (lock p v a b c r t) :=
  ((Nice.const _).mul ⟨_,locField h.p1 _ _⟩).sub ((Nice.const _).mul ⟨_,h.val⟩)

theorem Local.pos (h : Local p v a b c r l M K V) : 0 < lockBound r l M K V := by
  have hm := h.plus.high;have hl := h.plus.low;have hk := h.plus.pos
  have hv := h.val.nn;have hr := taper_pos h.radius
  unfold lockBound;positivity

theorem Local.constant (h : Local p v a b c r l M K V) (t : ℝ) :
    |coeff a b c r t * b t| ≤ lockBound r l M K V := by
  have hm := h.plus.high;have hl := h.plus.low;have hk := h.plus.pos
  have hv := h.val.nn;have hr := taper_pos h.radius
  rw [abs_mul,lockBound]
  refine (mul_le_mul (h.plus.co h.minus _ _ _) (h.minus.field.bound t) (abs_nonneg _)
    (by positivity)).trans ?_
  rw [one_div,inv_mul_eq_div]
  exact le_add_of_nonneg_right (by positivity)

theorem Local.matching (h : Local p v a b c r l M K V) (t : ℝ)
    (he : cut c r u ≠ 0 → v u = blend (p u) (a u) (b u)) :
    |cut c r u*((a t+b t)*p u-v u-b t)| ≤ 3*K*rad (u-t) := by
  have hk := h.plus.pos;have hu := rad_nn (u-t)
  by_cases hz : cut c r u = 0
  · rw [hz,zero_mul,abs_zero];positivity
  rw [he hz,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (cut_abs _ _ _)).trans
  have hi : (a t+b t)*p u-blend (p u) (a u) (b u)-b t =
      -(p u*((a u-a t)+(b u-b t)))+(b u-b t) := by unfold blend;ring
  rw [hi]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul]
  have hy := (mul_le_of_le_one_left (abs_nonneg _) (h.p1.bound u)).trans
    (abs_add_le (a u-a t) (b u-b t))
  linarith only [hy,h.plus.reg t u,h.minus.reg t u]

theorem Local.freeze (h : Local p v a b c r l M K V) (t : ℝ) :
    ∀ᵐ u : ℝ, |lock p v a b c r t u - coeff a b c r t * b t| ≤ lockBound r l M K V*rad (u-t) := by
  filter_upwards [h.repr] with u he
  have hl := h.plus.low
  have hm := h.plus.high
  have hd := h.plus.den h.minus t
  have hx : (lock p v a b c r t u - coeff a b c r t * b t)*(a t+b t) =
      cut c r t * (cut c r u*((a t+b t)*p u-v u-b t) +
        (cut c r u-cut c r t)*(v u+b t)) := by
    unfold lock localize
    linarith only [congrArg (fun y => y*(v u+b t)) (h.plus.identity h.minus c r t)]
  have hs : |(cut c r u-cut c r t)*(v u+b t)| ≤ taper r*rad (u-t)*(V+M) := by
    rw [abs_mul]
    exact mul_le_mul (cut_reg c h.radius t u)
      ((abs_add_le _ _).trans (add_le_add (h.val.bound u) (h.minus.field.bound t)))
      (abs_nonneg _) (mul_nonneg (taper_pos h.radius).le (rad_nn _))
  have hy : |lock p v a b c r t u - coeff a b c r t * b t| * (a t+b t) ≤
      3*K*rad (u-t)+taper r*rad (u-t)*(V+M) := by
    rw [←abs_of_pos (hl.trans_le hd),←abs_mul,hx,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (cut_abs _ _ _)).trans
    exact (abs_add_le _ _).trans (add_le_add (h.matching t he) hs)
  rw [lockBound,add_mul]
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (rad_nn _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans (hy.trans_eq (by ring))

end Impact.Phase

