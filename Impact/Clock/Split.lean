import Impact.Choice.Mixing
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! A volume-preserving change of trade time. The two affine branches
meet at a single prescribed point c. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

def front (c t : ℝ) := if t ≤ c then (1:ℝ) else 0
def portion (c : ℝ) (p : ℝ × ℝ) :=
  if p.2 < p.1 then (min p.1 c - min p.2 c) / (p.1 - p.2) else 0
def modulate (a e : ℝ) := 1 + e*a
def warp (c e t : ℝ) := t + e * (min t c - c*t)
def slope (c e t : ℝ) := modulate (front c t - c) e
def back (c e y : ℝ) :=
  if y ≤ warp c e c then y / modulate (1-c) e else (y-e*c)/modulate (-c) e

variable {c e t u : ℝ}

theorem front_meas (c : ℝ) : Measurable (front c) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

theorem portion_meas (c : ℝ) : Measurable (portion c) := by
  unfold portion
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    (((measurable_fst.min measurable_const).sub (measurable_snd.min measurable_const)).div
      (measurable_fst.sub measurable_snd)) measurable_const

theorem front_mem (c t : ℝ) : front c t ∈ Icc (0:ℝ) 1 := by
  unfold front;split <;> norm_num

theorem portion_mem (c : ℝ) (p : ℝ × ℝ) : portion c p ∈ Icc (0:ℝ) 1 := by
  unfold portion;split
  next hl =>
    have hp := sub_pos.mpr hl
    refine ⟨div_nonneg (sub_nonneg.mpr (min_le_min hl.le le_rfl)) hp.le,
      (div_le_iff₀ hp).mpr ?_⟩
    by_cases hu : p.2 ≤ c
    · rw [min_eq_left hu];linarith [min_le_left p.1 c]
    · rw [min_eq_right (not_le.mp hu).le];linarith [min_le_right p.1 c]
  · norm_num

theorem centered {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    |a-c| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1,hc.2],by linarith [ha.2,hc.1]⟩

theorem mod_bound {a : ℝ} (ha : |a| ≤ 1) (he : |e| < 1/2) :
    1/2 < modulate a e ∧ modulate a e < 2 := by
  have h : |e*a| < 1/2 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg e) ha) he
  unfold modulate
  exact ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩

theorem mod_pos {a : ℝ} (ha : |a| ≤ 1) (he : |e| < 1/2) :
    0 < modulate a e := (by norm_num : (0:ℝ)<1/2).trans (mod_bound ha he).1

theorem slope_pos (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) (t : ℝ) :
    0 < slope c e t := mod_pos (centered (front_mem c t) hc) he

theorem warp_diff (c e : ℝ) (htu : u < t) :
    warp c e t - warp c e u = (t-u)*modulate (portion c (t,u)-c) e := by
  have hh := (sub_pos.mpr htu).ne'
  simp only [warp,modulate,portion,if_pos htu]
  field_simp
  ring

theorem warp_mono (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) :
    StrictMono (warp c e) := by
  intro u t ht
  rw [←sub_pos,warp_diff _ _ ht]
  exact mul_pos (sub_pos.mpr ht) (mod_pos (centered (portion_mem _ _) hc) he)

theorem warp_left (ht : t ≤ c) : warp c e t = modulate (1-c) e*t := by
  rw [warp,min_eq_left ht,modulate];ring

theorem warp_right (ht : c ≤ t) : warp c e t = modulate (-c) e*t+e*c := by
  rw [warp,min_eq_right ht,modulate];ring

theorem slope_meas (c e : ℝ) : Measurable (slope c e) :=
  measurable_const.add (measurable_const.mul ((front_meas c).sub measurable_const))

theorem back_meas (c e : ℝ) : Measurable (back c e) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_id.div_const _) ((measurable_id.sub measurable_const).div_const _)

theorem back_warp (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) (t : ℝ) :
    back c e (warp c e t) = t := by
  unfold back
  by_cases ht : t ≤ c
  · rw [if_pos ((warp_mono hc he).monotone ht),warp_left ht]
    exact mul_div_cancel_left₀ t (mod_pos (centered (right_mem_Icc.mpr zero_le_one) hc) he).ne'
  have hp : |(-c)| ≤ 1 := by simpa using centered (left_mem_Icc.mpr zero_le_one) hc
  rw [if_neg (not_le.mpr (warp_mono hc he (not_le.mp ht))),warp_right (not_le.mp ht).le,
    add_sub_cancel_right]
  exact mul_div_cancel_left₀ t (mod_pos hp he).ne'

end Impact.Clock
