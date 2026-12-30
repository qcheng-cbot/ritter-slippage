import Impact.Clock.Near
/-! Leading orders of the two fields near the end. The forward
field is Lipschitz at the end after removing its constant input. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice
open Moving

variable {m : ℝ → Mix} {M t L r : ℝ}

def margin (M r : ℝ) := allowance (1/2) (band M r + |r|)

theorem Anchor.lipschitz (h : Anchor m M L r) (ht : 1/2 ≤ t) (hw : t ≤ 1) :
    |(past (Z m) t+L)-forward m L 1| ≤ margin M r*(1-t) := by
  let v := fun u => unit.dom.indicator (fun x => Z m x-r) u+r
  have hv : Nice v := (((show Nice (Z m) from ⟨_,h.legal.z⟩).sub
    (Nice.const r)).ind unit.meas).add (Nice.const r)
  have he : Strict.past v = Strict.past (Z m) := by
    ext w
    apply unit.mass_congr
    intro u hu
    simp only [v,indicator_of_mem hu,sub_add_cancel]
  have hb := h.bound.2
  have hd : 0 < band M r + |r| := by positivity
  have hg : Drift v t (1-t) (band M r+|r|) := by
    refine ⟨r,by linarith,?_⟩
    filter_upwards [(ae_restrict_iff' unit.meas).mp h.near] with u hu
    by_cases hx : u ∈ unit.dom
    · have hy := (hu hx).2
      have hz := sqrt_triangle u t 1
      rw [abs_of_nonpos (sub_nonpos.mpr (show u ≤ 1 from hx.2)),neg_sub,
        abs_of_nonneg (sub_nonneg.mpr hw)] at hz
      simp only [v,indicator_of_mem hx,sub_add_cancel]
      exact hy.trans (mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) hz
        (Real.sqrt_nonneg _) hd.le)
    simp only [v,indicator_of_notMem hx,zero_add,sub_self,abs_zero]
    positivity
  rw [forward,clip_eq (right_mem_Icc.mpr zero_le_one),add_sub_add_right_eq_sub,
    ←he,abs_sub_comm]
  exact hg.past hv le_rfl hw (by norm_num) ht hd

theorem Anchor.end_order (h : Anchor m M L r) (ht : t ∈ Icc (0:ℝ) 1) :
    |future (X m) t - F (1-t)*billRate r| ≤ 2*width M r*(1-t) := by
  have hx : Nice (X m) := ⟨_,h.legal.x⟩
  have hh := hx.sub (Nice.const (billRate r))
  have hp := h.bound.1
  have hd := sub_nonneg.mpr ht.2
  rw [←future_const _ ht.1,←future_sub hx (Nice.const _),future]
  apply abs_integral_le_integral_abs.trans
  trans Strict.future (fun _ => width M r*Real.sqrt (1-t)) t
  · apply integral_mono_ae (mult_ig (G_intR unit t) hh).abs
      (mult_ig (G_intR unit t) (Nice.const _))
    filter_upwards [h.near] with u hu
    rw [abs_mul,abs_of_nonneg (G_nn _)]
    rcases le_total u t with hu'|hu'
    · rw [G_zero (sub_nonpos.mpr hu'),zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left
      (hu.1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left hu' _)) hp.le))
      (G_nn _)
  rw [future_const _ ht.1]
  have hb : F (1-t) ≤ 2*Real.sqrt (1-t) := by
    linarith [simple_bound hd (sub_le_self _ ht.1),Real.sqrt_nonneg (1-t)]
  apply (mul_le_mul_of_nonneg_right hb
    (mul_nonneg hp.le (Real.sqrt_nonneg (1-t)))).trans
  exact le_of_eq (by
    rw [show 2*Real.sqrt (1-t)*(width M r*Real.sqrt (1-t)) =
      2*width M r*(Real.sqrt (1-t))^2 by ring,Real.sq_sqrt hd])

end Impact.Clock
