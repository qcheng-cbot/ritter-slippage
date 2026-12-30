import Impact.Moving.Energy
/-! Splitting a single interval at every interior point controls its
square integral by the energy. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

variable {f : ℝ → ℝ} {r h : ℝ}

theorem sq_nn (f : ℝ → ℝ) : 0 ≤ sq f := integral_nonneg (fun _ => sq_nonneg _)

theorem Held.energy_nn (hf : Held f) : 0 ≤ energy f := by
  have h : 0 ≤ ∫ r, density f r ∂posReal := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.rpow_nonneg (show 0 < r from hr).le _) (sq_nn _)
  rw [hf.transfer.2] at h
  linarith only [h]

theorem box_int (hr : 0 ≤ r) (x : ℝ) :
    box f r x = ∫ y in x..x+r, f y :=
  (intervalIntegral.integral_of_le (le_add_of_nonneg_right hr)).symm

theorem Held.box_out (hf : Held f) {x : ℝ} (hx : x ∉ Icc (-r) 1) : box f r x = 0 := by
  unfold box
  rw [←integral_indicator measurableSet_Ioc]
  have he : (Ioc x (x+r)).indicator f = fun _ => 0 := by
    ext y
    by_cases hy : y ∈ Ioc x (x+r)
    · rw [indicator_of_mem hy]
      apply hf.off
      intro ht
      change 0 < y ∧ y ≤ 1 at ht
      exact hx ⟨by linarith [hy.2],by linarith [hy.1]⟩
    · rw [indicator_of_notMem hy]
  rw [he,integral_zero]

theorem Held.box_cont (hf : Held f) (hr : 0 ≤ r) :
    Continuous (box f r) := by
  have hi : ∀ a b, IntervalIntegrable f volume a b :=
    fun a b => hf.ig.intervalIntegrable
  let s := fun x => ∫ y in (0:ℝ)..x, f y
  have hc : Continuous s := intervalIntegral.continuous_primitive hi _
  have he : box f r = fun x => s (x+r)-s x := by
    ext x
    rw [box_int hr]
    unfold s
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x (x+r))]
  rw [he]
  exact (hc.comp (continuous_id.add continuous_const)).sub hc

theorem Held.box_ig (hf : Held f) (hr : 0 ≤ r) :
    Integrable (fun x => box f r x ^ 2) := by
  apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (-r) 1) ?_).mp
  · exact ((hf.box_cont hr).pow 2).integrableOn_Icc
  intro x hx
  by_contra hn;apply hx
  simp [hf.box_out hn]

theorem Held.box_add (hf : Held f) (hr : 0 ≤ r) (hh : 0 ≤ h) (x : ℝ) :
    box f (r+h) x = box f r x + box f h (x+r) := by
  rw [box_int hr,box_int hh,box_int (add_nonneg hr hh),add_assoc x r h,
    intervalIntegral.integral_add_adjacent_intervals hf.ig.intervalIntegrable hf.ig.intervalIntegrable]

theorem Held.box_split (hf : Held f) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    sq (box f (r+h)) ≤ 2 * (sq (box f r) + sq (box f h)) := by
  have hi := hf.box_ig hr
  have hj := (hf.box_ig hh).comp_add_right r
  unfold sq
  rw [←integral_add_right_eq_self (fun t => (box f h t)^2) r,←integral_add hi hj,←integral_const_mul]
  apply integral_mono (hf.box_ig (add_nonneg hr hh)) ((hi.add hj).const_mul _)
  intro x
  change box f (r+h) x ^ 2 ≤ 2 * (box f r x ^ 2 + box f h (x+r) ^ 2)
  rw [hf.box_add hr hh];linarith only [sq_nonneg (box f r x - box f h (x+r))]

theorem density_bound (f : ℝ → ℝ) (hr : 0 < r) (hh : r ≤ h) :
    sq (box f r) ≤ h^(9/4:ℝ) * density f r := by
  rw [density,←mul_assoc]
  have he : 1 ≤ h^(9/4:ℝ)*weight r := by
    unfold weight
    rw [show (-9/4:ℝ) = -(9/4:ℝ) by ring,Real.rpow_neg hr.le,←div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (Real.rpow_le_rpow hr.le hh (by norm_num))
  exact le_mul_of_one_le_left (sq_nn _) he

theorem Held.single (hf : Held f) (hh : 0 < h) :
    h*sq (box f h) ≤ 13 * h^(9/4:ℝ)*energy f := by
  have hi := hf.transfer.1
  have hi' : IntervalIntegrable (density f) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le]
    exact hi.mono_measure (Measure.restrict_mono_set _ Ioc_subset_Ioi_self)
  have hj : IntervalIntegrable (fun r => density f (h-r)) volume 0 h := by
    simpa using (hi'.comp_sub_left h).symm
  have hl : (∫ r in (0:ℝ)..h, density f r) ≤ 16/5 * energy f := by
    rw [←hf.transfer.2,intervalIntegral.integral_of_le hh.le]
    apply integral_mono_measure (Measure.restrict_mono_set _ Ioc_subset_Ioi_self) _ hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.rpow_nonneg (show 0 < r from hr).le _) (sq_nn _)
  have hd := intervalIntegral.integral_mono_on_of_le_Ioo (f:=fun _ => sq (box f h))
    (g:=fun r => 2 * h^(9/4:ℝ) * (density f r+density f (h-r))) hh.le
    intervalIntegrable_const ((hi'.add hj).const_mul _) (by
      intro r hr
      have hu := sub_pos.mpr hr.2
      have he := hf.box_split hr.1.le hu.le
      rw [add_sub_cancel] at he
      linarith only [he,density_bound f hr.1 hr.2.le,
        density_bound f hu (sub_le_self _ hr.1.le)])
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hi' hj,intervalIntegral.integral_comp_sub_left,sub_self,sub_zero] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left hl
    (Real.rpow_nonneg hh.le (9/4)),mul_nonneg (Real.rpow_nonneg hh.le (9/4)) hf.energy_nn]

end Impact.Moving
