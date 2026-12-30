import Impact.Finite.Cost
import Impact.Relax.Truncate
/-! The balanced truncation applies also to measurable finite-energy
rates. In particular it preserves a positive amount of volume. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.FiniteRate
open Strict Relax

structure Scaled (v : ℝ → ℝ) : Prop where
  meas : Measurable v
  sq : Sq v
  bal : unit.mass v = 0
  eq : energy v = size v

variable {v f g : ℝ → ℝ} {r : ℝ}

theorem add_mass (hf : Integrable f μ) (hg : Integrable g μ) :
    unit.mass (fun t => f t+g t) = unit.mass f + unit.mass g := integral_add hf hg

theorem sub_mass (hf : Integrable f μ) (hg : Integrable g μ) :
    unit.mass (fun t => f t-g t) = unit.mass f - unit.mass g := integral_sub hf hg

theorem within (hv : Measurable v) (hr : r ≤ 512) : Choice.Nice (cut v r) := by
  have hc : Continuous (clip r) := by unfold clip;fun_prop
  exact ⟨512,hc.measurable.comp hv,fun t => clip_limit hr (v t)⟩

theorem cap (hv : Measurable v) (hr : r ≤ 512) : Sq (cut v r) :=
  MemLp.of_bound (within hv hr).meas.aestronglyMeasurable 512
    (Eventually.of_forall fun t => (Real.norm_eq_abs _).trans_le (clip_limit hr (v t)))

namespace Scaled

theorem neg (h : Scaled v) : Scaled (-v) := by
  refine ⟨h.meas.neg,h.sq.neg,Choice.mass_neg _ h.bal,?_⟩
  simp only [energy,size,Pi.neg_apply,neg_sq,abs_neg];exact h.eq

theorem le_one (h : Scaled v) : size v ≤ 1 := by
  have hi := integr h.sq
  have hm : unit.mass (fun x => 2*|v x|) ≤ unit.mass (fun x => v x^2+1) :=
    integral_mono (hi.abs.const_mul 2) (h.sq.integrable_sq.add (integrable_const _))
      (fun x => by
        dsimp only
        nlinarith only [sq_abs (v x),sq_nonneg (|v x|-1)])
  rw [unit.mass_mul,add_mass h.sq.integrable_sq (integrable_const _),unit.mass_const,unit_len] at hm
  change 2*size v ≤ energy v+1*1 at hm
  linarith only [hm,h.eq]

theorem tail_ig (h : Scaled v) : Integrable (fun t => loss (v t)) μ := by
  apply h.sq.integrable_sq.mono' (loss_cont.measurable.comp h.meas).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (loss_abs _)]
  linarith only [loss_abs (v t),loss_bound (v t)]

theorem tail (h : Scaled v) :
    512*unit.mass (fun t => loss (v t)) ≤ size v := by
  rw [←h.eq,←Cell.mass_mul]
  exact integral_mono (h.tail_ig.const_mul _) h.sq.integrable_sq (fun _ => loss_bound _)

theorem small (h : Scaled v) : unit.mass (cut v (size v/4)) ≤ 0 := by
  let r := size v/4
  have hn := size_nn v
  have hr : 0 ≤ r := by unfold r;positivity
  have hu : r ≤ 512 := by unfold r;linarith [h.le_one]
  have hi := integr h.sq
  have hj : Integrable (fun t => |v t|-v t) μ := hi.abs.sub hi
  have hk : Integrable (fun t => r-1/2*(|v t|-v t)) μ :=
    (integrable_const _).sub (hj.const_mul _)
  have ht : unit.mass (cut v r) ≤
      unit.mass (fun t => r-1/2*(|v t|-v t)+loss (v t)) :=
    integral_mono (within h.meas hu).ig (hk.add h.tail_ig)
      (fun t => (clip_stats hr (v t)).2.2)
  rw [add_mass hk h.tail_ig,sub_mass (integrable_const r) (hj.const_mul _),unit.mass_const,
    unit_len,unit.mass_mul,sub_mass hi.abs hi,h.bal] at ht
  have hh := h.tail
  unfold r size at *
  linarith only [ht,hh,hn]

theorem balance (h : Scaled v) (he : 0 ≤ unit.mass (cut v 512)) :
    ∃ r ∈ Icc (size v/4) 512, unit.mass (cut v r) = 0 := by
  have h0 := size_nn v
  have h1 := h.le_one
  let f := fun r => cut v (max 0 (min r 512))
  have hh : Continuous (fun r => unit.mass (f r)) := by
    apply continuous_of_dominated (F:=f) (bound:=fun _ => 512)
      (fun b => (within h.meas (max_le (by norm_num) (min_le_right b 512))).meas.aestronglyMeasurable)
      _ (unit.intg continuous_const)
    · exact ae_of_all _ fun t => by unfold f Relax.cut clip;fun_prop
    · intro b
      exact ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le
        (clip_limit (max_le (by norm_num) (min_le_right b 512)) _)
  have hl : size v/4 ≤ 512 := by linarith
  obtain ⟨r,hr,hr0⟩ := intermediate_value_Icc hl hh.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from
      ⟨by simpa only [f,min_eq_left hl,max_eq_right (show 0 ≤ size v/4 by linarith)] using h.small,
       by simpa only [f,min_self,max_eq_right (by norm_num : (0:ℝ) ≤ 512)] using he⟩)
  exact ⟨r,hr,by simpa only [f,min_eq_left hr.2,max_eq_right (le_trans (by linarith : 0 ≤ size v/4) hr.1)] using hr0⟩

end Scaled
end Impact.FiniteRate
