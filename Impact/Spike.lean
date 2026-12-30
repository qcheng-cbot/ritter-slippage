import Impact.Variation
/-!
A localized, volume-neutral perturbation with nonvanishing mean signal.
All constants are chosen for slack, not for numerical sharpness.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict

theorem inverse_root (x : ℝ) : root x * |root x| = x := by
  rcases le_total 0 x with h|h
  · rw [root_pos h,abs_of_nonneg (Real.sqrt_nonneg _),← sq,Real.sq_sqrt h]
  · rw [root_neg h,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _),neg_mul,← sq,
      Real.sq_sqrt (neg_nonneg.mpr h),neg_neg]

theorem holder (x y : ℝ) : (root x - root y)^2 ≤ 2*|x-y| := by
  have hl (a b : ℝ) : (a-b)^2 ≤ 2*abs (a*|a| - b*|b|) := by
    have h1 := le_abs_self (a*|a| - b*|b|)
    have h2 := neg_le_abs (a*|a| - b*|b|)
    rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
    · rw [abs_of_nonneg ha,abs_of_nonneg hb] at h1 h2 ⊢
      rcases le_total a b with he|he <;> nlinarith
    · rw [abs_of_nonneg ha,abs_of_nonpos hb] at h1 h2 ⊢
      nlinarith [sq_nonneg (a+b)]
    · rw [abs_of_nonpos ha,abs_of_nonneg hb] at h1 h2 ⊢
      nlinarith [sq_nonneg (a+b)]
    · rw [abs_of_nonpos ha,abs_of_nonpos hb] at h1 h2 ⊢
      rcases le_total a b with he|he <;> nlinarith
  simpa only [inverse_root] using hl (root x) (root y)

theorem spike (c : Cell) {e : ℝ} (he : 0 < e) :
    ∃ x, Continuous x ∧ (∀ t ∉ c.dom, x t = 0) ∧ c.mass x = 0 ∧
      (∀ t, |x t| ≤ 5*e^2) ∧ c.len*(e/5) ≤ c.mass (fun t => root (x t)) := by
  let w : Mix := ⟨⟨4/5,e,by norm_num,he.le⟩,
    ⟨1/5,2*e,by norm_num,by positivity⟩,by norm_num⟩
  obtain ⟨x,hx,h0,hm,hq,_,hb⟩ := local_path (r:=1/4) (by norm_num) c w
  have hw : w.x = 0 := by unfold w Mix.x Side.p;dsimp;ring
  have hs : w.z = 2*e/5 := by unfold w Mix.z Side.q;dsimp;ring
  rw [hw,mul_zero,mul_zero] at hm
  rw [hs] at hq
  refine ⟨x,hx,h0,hm,?_,?_⟩
  · intro t
    refine (hb t).trans_eq ?_
    change e^2+(2*e)^2 = 5*e^2
    ring
  · rw [hq]
    apply mul_le_mul_of_nonneg_left _ c.pos.le
    linarith only [mul_le_mul_of_nonneg_right (shape_lower 1 (r:=1/4) (by norm_num)) he.le]

theorem pointwise {a b P Q m e s R : ℝ} (hm : 0 < m) (he : 0 < e) (he' : e ≤ 1)
    (hs : 0 ≤ s) (ha : |a| ≤ (e/100)^2) (hb : |b| ≤ 5*e^2)
    (hP : |P| ≤ R) (hQ : |Q+m| ≤ m/100)
    (hsmall : (5*R+42*s)*e ≤ m/100) :
    b*P + (root (a+b)-root a)*Q + s*(fee (a+b)-fee a) ≤ m*e/10 - m*root b := by
  have ha' : |root a| ≤ e/100 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,root_sq]
    exact ha
  have hd : |root (a+b) - root b| ≤ 2*e/100 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (holder _ _).trans
    rw [add_sub_cancel_right]
    nlinarith
  have hdel : |root (a+b) - root a| ≤ 4*e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (holder _ _).trans
    rw [add_sub_cancel_left]
    nlinarith
  have hQ' := mul_le_mul hdel hQ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hQ'
  have hm' := mul_le_mul_of_nonneg_left (show root b - (root (a+b)-root a) ≤ 3*e/100 by
    linarith only [abs_le.mp hd,abs_le.mp ha']) hm.le
  have hP' := mul_le_mul hb hP (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hP'
  have hfee : fee (a+b)-fee a ≤ 42*e^2 := by
    have h6 : |a+b| ≤ 6*e^2 := by linarith [abs_add_le a b,sq_nonneg e]
    have h0 : |a+b| ≤ 6 := by nlinarith
    have h' := mul_le_mul h6 h0 (abs_nonneg _) (by positivity)
    rw [← sq,sq_abs] at h'
    unfold fee
    linarith only [h',h6,sq_nonneg a,abs_nonneg a]
  linarith only [le_abs_self (b*P),hP',le_abs_self ((root (a+b)-root a)*(Q+m)),
    hQ',hm',mul_le_mul_of_nonneg_left hfee hs,mul_le_mul_of_nonneg_right hsmall he.le,
    mul_pos hm he]

end Strict
end Impact
