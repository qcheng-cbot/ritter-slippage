import Impact.Choice.Mixing
/-! A sharp modulus for the fields and a bounded extension for data on an
arbitrary subset of the time axis. The latter also works on an empty set. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Strict Choice
open Relax hiding cut reflect

def rad (x : ℝ) := |x| ^ (3/4:ℝ)

variable {a b c d h r K M m t u w : ℝ} {v : ℝ → ℝ}

theorem rad_nn (x) : 0 ≤ rad x := Real.rpow_nonneg (abs_nonneg _) _
@[simp] theorem rad_zero : rad 0 = 0 := by norm_num [rad]
theorem rad_eq (h : 0 ≤ a) : rad a = a ^ (3/4:ℝ) := by rw [rad,abs_of_nonneg h]
theorem rad_pos (h : 0 < a) : 0 < rad a := by rw [rad_eq h.le];positivity
theorem rad_swap (a b : ℝ) : rad (a-b) = rad (b-a) := by rw [rad,rad,abs_sub_comm]
theorem rad_rev (a : ℝ) : rad (-a) = rad a := by rw [rad,rad,abs_neg]
theorem rad_mono (h : |a| ≤ |b|) : rad a ≤ rad b :=
  Real.rpow_le_rpow (abs_nonneg _) h (by norm_num)
theorem rad_sum (a b : ℝ) : rad (a+b) ≤ rad a + rad b :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (show 0 ≤ (3/4:ℝ) by norm_num)).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) (by norm_num) (by norm_num))
theorem rad_low (h : |a| ≤ 1) : |a| ≤ rad a := by
  by_cases ha : a = 0
  · simp [ha]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
    (abs_pos.mpr ha) h (show (3/4:ℝ) ≤ 1 by norm_num)
theorem rad_small (hh : 0 ≤ h) (h1 : h ≤ 1) : h ≤ rad h :=
  (abs_of_nonneg hh).symm.trans_le (rad_low (by rwa [abs_of_nonneg hh]))
theorem rad_add (a b c : ℝ) : rad (a-c) ≤ rad (a-b) + rad (b-c) := by
  simpa only [sub_add_sub_cancel] using rad_sum (a-b) (b-c)
theorem rad_sq (hh : 0 < h) : rad h * rad h = h ^ (3/2:ℝ) := by
  rw [rad_eq hh.le,← Real.rpow_add hh];norm_num

theorem diff_bound (ht : 0 ≤ t) (h : t ≤ w) (hw : w ≤ 1) :
    unit.mass (fun u => |G (u-t)-G (u-w)|) ≤ 3*rad (w-t) := by
  refine (diff_kernel ht h hw).trans ?_
  rw [F,posPow_of_nonneg _ (sub_nonneg.mpr h),←rad_eq (sub_nonneg.mpr h)]
  linarith only [rad_nn (w-t)]

theorem pot_right (hv : Relax.Field M v) (ht : 0 ≤ t) (hw : w ≤ 1) (h : t ≤ w) :
    |future v t - future v w| ≤ 3*M*rad (w-t) := by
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
  linarith only [mul_le_mul_of_nonneg_left (diff_bound ht h hw) hv.nn]

theorem pot (hv : Relax.Field M v) (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    |future v t - future v w| ≤ 3*M*rad (w-t) := by
  rcases le_total t w with h|h
  · exact pot_right hv ht.1 hw.2 h
  rw [abs_sub_comm,rad_swap]
  exact pot_right hv hw.1 ht.2 h

theorem pot' (hv : Relax.Field M v) (ht : t ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    |past v t - past v w| ≤ 3*M*rad (w-t) := by
  rw [reflect,reflect,rad_swap w t,show t-w = 1-w-(1-t) by ring]
  exact pot (refl_field hv)
    ⟨by linarith [ht.2],by linarith [ht.1]⟩ ⟨by linarith [hw.2],by linarith [hw.1]⟩

def Regular (f : ℝ → ℝ) (K : ℝ) := ∀ t u, |f u - f t| ≤ K*rad (u-t)

theorem Regular.cont (h : Regular v K) : Continuous v := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have hc : Continuous (fun y => K*rad (y-x)) := by unfold rad;fun_prop (disch:=norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => 0)
    (h:=fun y => K*rad (y-x)) tendsto_const_nhds
  · simpa using (hc.continuousAt (x:=x)).tendsto
  · exact Eventually.of_forall (fun _ => dist_nonneg)
  exact Eventually.of_forall fun y => by rw [Real.dist_eq];apply h

end Impact.Phase

