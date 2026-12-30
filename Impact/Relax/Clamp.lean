import Impact.Normalization
/-! A balanced truncation. Discarding all very large sells and using
a second, adjustable ceiling on buys preserves a negative round trip. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax
open Strict

def clip (r x : ℝ) := max (-512) (min r x)
def cut (v : ℝ → ℝ) (r t : ℝ) := clip r (v t)
def loss (x : ℝ) := max 0 (-512-x)

@[fun_prop] theorem cut_cont {v : ℝ → ℝ} (hv : Continuous v) (r : ℝ) :
    Continuous (cut v r) := by unfold cut clip;fun_prop

@[fun_prop] theorem loss_cont : Continuous loss := by unfold loss;fun_prop

variable {r x B : ℝ} {v : ℝ → ℝ}

theorem clip_abs (hr : 0 ≤ r) (x : ℝ) : |clip r x| ≤ |x| := by
  unfold clip
  rcases le_total r x with h|h
  · rw [min_eq_left h,max_eq_right (by linarith : -512 ≤ r),abs_of_nonneg hr,abs_of_nonneg (hr.trans h)]
    exact h
  rw [min_eq_right h]
  rcases le_total (-512) x with he|he
  · rw [max_eq_right he]
  rw [max_eq_left he,abs_of_nonpos (by linarith : x ≤ 0),abs_of_nonpos (by norm_num : (-512:ℝ) ≤ 0)]
  linarith

theorem clip_limit (hr : r ≤ 512) (x : ℝ) : |clip r x| ≤ 512 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) ((min_le_left _ _).trans hr)⟩

theorem loss_abs (x : ℝ) : 0 ≤ loss x := le_max_left _ _

theorem loss_bound (x : ℝ) : 512 * loss x ≤ x^2 := by
  unfold loss
  rcases le_total 0 (-512-x) with h|h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (x+256)]
  · rw [max_eq_left h, mul_zero];exact sq_nonneg _

theorem clip_stats (hr : 0 ≤ r) (x : ℝ) :
    |clip r x-x| + (clip r x-x) = 2*loss x ∧
    512*loss x ≤ fee x - fee (clip r x) ∧
    clip r x ≤ r - 1/2*(|x|-x) + loss x := by
  unfold clip loss fee
  rcases le_total r x with h|h
  · rw [min_eq_left h,max_eq_right (by linarith : -512 ≤ r),
      abs_of_nonneg hr,abs_of_nonneg (hr.trans h),abs_of_nonpos (sub_nonpos.mpr h),
      max_eq_left (by linarith : -512-x ≤ 0)]
    have := pow_le_pow_left₀ hr h 2
    exact ⟨by ring,by linarith,by linarith⟩
  rw [min_eq_right h]
  rcases le_total (-512) x with he|he
  · rw [max_eq_right he,max_eq_left (by linarith : -512-x ≤ 0),sub_self,abs_zero]
    refine ⟨by ring,by linarith,?_⟩
    rcases le_total 0 x with e|e
    · rw [abs_of_nonneg e];linarith
    · rw [abs_of_nonpos e];linarith
  rw [max_eq_left he,max_eq_right (by linarith : 0 ≤ -512-x),
    abs_of_nonneg (by linarith : 0 ≤ -512-x),abs_of_nonpos (by linarith : x ≤ 0),
    abs_of_nonpos (by norm_num : (-512:ℝ) ≤ 0)]
  exact ⟨by ring,by nlinarith,by linarith⟩

private theorem sqrt_drop {x y B : ℝ} (hb : 0 ≤ B) (hy : B/4 ≤ y) (hx : y ≤ x) :
    Real.sqrt B * |Real.sqrt x-Real.sqrt y| ≤ 2*|x-y| := by
  have h0 : 0 ≤ y := by linarith
  have h1 := Real.sqrt_le_sqrt hx
  have h2 : Real.sqrt B ≤ 2*Real.sqrt y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hb,mul_pow,Real.sq_sqrt h0]
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr hx)]
  have he : Real.sqrt B ≤ 2*(Real.sqrt x+Real.sqrt y) := by linarith [Real.sqrt_nonneg x]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h1),Real.sq_sqrt h0,
    Real.sq_sqrt (h0.trans hx)]

theorem clip_root (hb : 0 ≤ B) (h1 : B ≤ 1) (hr : B/4 ≤ r) (x : ℝ) :
    Real.sqrt B * |root (clip r x)-root x| ≤ 2*|clip r x-x| := by
  have hr0 : 0 ≤ r := by linarith
  unfold clip
  rcases le_total r x with h|h
  · rw [min_eq_left h,max_eq_right (by linarith : -512 ≤ r),root_pos hr0,root_pos (hr0.trans h),
      abs_sub_comm,abs_sub_comm r]
    exact sqrt_drop hb hr h
  rw [min_eq_right h]
  rcases le_total (-512) x with he|he
  · simp [max_eq_right he]
  rw [max_eq_left he,root_neg (by norm_num : (-512:ℝ) ≤ 0),root_neg (by linarith : x ≤ 0),
    neg_sub_neg,neg_neg]
  have e : -512-x = -x-512 := by ring
  rw [e]
  exact sqrt_drop hb (by linarith) (by linarith)

theorem tail_bound (hv : Normalized v) :
    512*unit.mass (fun t => loss (v t)) ≤ size v := by
  rw [← hv.scale,←unit.mass_mul]
  exact unit.mass_mono (continuous_const.mul (loss_cont.comp hv.round.1)) (hv.round.1.pow _)
    (fun t _ => loss_bound _)

theorem find_cut (hv : Normalized v) (he : 0 ≤ unit.mass (cut v 512)) :
    ∃ r ∈ Icc (size v/4) 512, unit.mass (cut v r) = 0 := by
  have h0 := size_nn v
  have h1 := hv.le_one
  have hc := hv.round.1
  let f := fun r => cut v (max 0 (min r 512))
  have hh : Continuous (fun r => unit.mass (f r)) := by
    apply continuous_of_dominated (F:=f) (bound:=fun _ => 512)
      (fun _ => (cut_cont hc _).aestronglyMeasurable) _ (unit.intg continuous_const)
    · exact ae_of_all _ fun _ => by unfold f cut clip;fun_prop
    · intro b
      exact ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]
        exact clip_limit (max_le (by norm_num) (min_le_right b 512)) _
  have ha : unit.mass (cut v (size v/4)) ≤ 0 := by
    have ht := unit.mass_mono (cut_cont hc (size v/4))
      (show Continuous (fun t => size v/4 - 1/2*(|v t|-v t) + loss (v t)) by fun_prop)
      (fun t _ => (clip_stats (by linarith : 0 ≤ size v/4) (v t)).2.2)
    rw [unit.mass_add (by fun_prop) (by fun_prop),unit.mass_sub continuous_const (by fun_prop),
        unit.mass_const,unit_len,unit.mass_mul,unit.mass_sub hc.abs hc,hv.round.2] at ht
    have htail := tail_bound hv
    unfold size at *
    linarith only [ht,htail,h0]
  have hl : size v/4 ≤ 512 := by linarith
  obtain ⟨r,hr,hr0⟩ := intermediate_value_Icc hl hh.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from
      ⟨by simpa only [f,min_eq_left hl,max_eq_right (show 0 ≤ size v/4 by linarith)] using ha,
       by simpa only [f,min_self,max_eq_right (by norm_num : (0:ℝ) ≤ 512)] using he⟩)
  exact ⟨r,hr,by simpa only [f,min_eq_left hr.2,max_eq_right (le_trans (by linarith : 0 ≤ size v/4) hr.1)] using hr0⟩

end Impact.Relax
