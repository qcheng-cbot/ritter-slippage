import Impact.Spike
/-!
No nonzero continuous round trip can be a local cost minimizer, even
in the uniform topology. Both the volume constraint and continuity
are preserved exactly.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict
variable {v : ℝ → ℝ} {t s ε : ℝ}

theorem small_cell (hv : Continuous v) (ht : t ∈ Ioo (0:ℝ) 1) (hz : v t = 0)
    (hq : future v t < 0) (e : ℝ) (he : 0 < e) :
    ∃ c : Cell, c.dom ⊆ unit.dom ∧
      ∀ x ∈ c.dom, |v x| ≤ (e/100)^2 ∧ |future v x + (-future v t)| ≤ (-future v t)/100 := by
  have hn := neg_pos.mpr hq
  obtain ⟨a,ha,ha'⟩ := Metric.continuousAt_iff.mp (hv.continuousAt (x:=t))
    ((e/100)^2) (by positivity)
  obtain ⟨b,hb,hb'⟩ := Metric.continuousWithinAt_iff.mp (future_cont hv t (Ioo_subset_Icc_self ht))
    ((-future v t)/100) (by positivity)
  let h := min (min a b / 2) (1-t)
  have hp : 0 < h := lt_min (by positivity) (sub_pos.mpr ht.2)
  let c : Cell := ⟨t,t+h,by linarith⟩
  have hs : c.dom ⊆ unit.dom := Ioc_subset_Ioc ht.1.le
    (show t+h ≤ 1 by linarith [show h ≤ 1-t from min_le_right _ _])
  refine ⟨c,hs,fun x hx => ?_⟩
  have h1 : dist x t < min a b := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx.1)]
    linarith [show x ≤ t+h from hx.2,show h ≤ min a b/2 from min_le_left _ _]
  have hu := ha' (h1.trans_le (min_le_left _ _))
  have hw := hb' (show x ∈ Icc 0 1 from unit.sub (hs hx)) (h1.trans_le (min_le_right _ _))
  rw [Real.dist_eq,hz,sub_zero] at hu
  rw [Real.dist_eq] at hw
  exact ⟨hu.le,hw.le⟩

theorem descent_pos (hv : Round v) (hs : 0 ≤ s) (hε : 0 < ε)
    (hp : ∃ x ∈ Icc (0:ℝ) 1, 0 < stock v x) :
    ∃ w, Round w ∧ (∀ t, |w t - v t| < ε) ∧ value w s < value v s := by
  obtain ⟨t,ht,hz,hq⟩ := zero_with_sign hv hp
  obtain ⟨M,hM,hb⟩ := bounded hv.1
  let m := -future v t
  have hm : 0 < m := neg_pos.mpr hq
  let R := (M+5+1)*(4/3)
  have hR : 0 < R := by unfold R; linarith
  let e := min (min 1 (ε/10)) (m/100/(5*R+42*s))
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have he'' : e ≤ ε/10 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : (5*R+42*s)*e ≤ m/100 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨c,hc,hnear⟩ := small_cell hv.1 ht hz hq e he
  obtain ⟨x,hx,hx0,hxm,hxb,hxs⟩ := spike c he
  have hm0 : unit.mass x = 0 := (localize c hc x hx0).trans hxm
  refine ⟨v+x, ⟨hv.1.add hx, ?_⟩,?_,?_⟩
  · exact (unit.mass_add hv.1 hx).trans (by rw [hv.2,hm0,add_zero])
  · intro u
    rw [Pi.add_apply,add_sub_cancel_left]
    nlinarith [hxb u]
  · have hb' : ∀ u ∈ unit.closed, |v u+x u| ≤ M+5 := by
      intro u hu
      exact (abs_add_le _ _).trans (add_le_add (hb _ hu) (by nlinarith [hxb u]))
    have hi := change hv.1 hx s
    have h0 : ∀ u ∉ c.dom, changeAt v x s u = 0 := fun u hu => change_zero s (hx0 u hu)
    have hg : Continuous (fun u => m*e/10 - m*root (x u)) := by fun_prop
    have hle : c.mass (changeAt v x s) ≤ c.mass (fun u => m*e/10 - m*root (x u)) := by
      apply setIntegral_mono_on (hi.1.mono_set hc) (c.intg hg) c.meas
      intro u hu
      exact pointwise hm he he' hs (hnear _ hu).1 (hxb u)
        (past_bound (hv.1.add hx) hb' u (hc hu)) (hnear _ hu).2 hsmall
    rw [c.mass_sub (g:=fun t => m * root (x t)) continuous_const (continuous_const.mul (root_cont.comp hx)),
      c.mass_const,c.mass_mul] at hle
    apply sub_neg.mp
    rw [hi.2,localize c hc _ h0]
    linarith only [hle,mul_le_mul_of_nonneg_left hxs hm.le,mul_pos (mul_pos c.pos hm) he]

theorem neg_round (hv : Round v) : Round (-v) := by
  refine ⟨hv.1.neg, ?_⟩
  simp only [Cell.mass,Pi.neg_apply,integral_neg]
  exact neg_eq_zero.mpr hv.2

theorem neg_value (v : ℝ → ℝ) (s : ℝ) : value (-v) s = value v s := by
  have he (x : ℝ) : root (-x) = -root x := by unfold root;rw [neg_neg];ring
  simp only [value,impact,form,integrand,expense,Pi.neg_apply,he,neg_mul_neg,neg_sq,abs_neg]

theorem descent (hv : Round v) (hn : ∃ t ∈ Icc (0:ℝ) 1, v t ≠ 0) (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ w, Round w ∧ (∀ t, |w t - v t| < ε) ∧ value w s < value v s := by
  obtain ⟨x,hx,h⟩ := stock_nonzero hv.1 hn
  rcases lt_or_gt_of_ne h with h|h
  · have hh : 0 < stock (-v) x := by
      simp only [stock,Pi.neg_apply,intervalIntegral.integral_neg]
      exact neg_pos.mpr h
    obtain ⟨w,hw,ha,hb⟩ := descent_pos (neg_round hv) hs hε ⟨x,hx,hh⟩
    refine ⟨-w,neg_round hw,fun t => ?_,?_⟩
    · rw [Pi.neg_apply,show -w t-v t = -(w t-(-v) t) by simp;ring,abs_neg]
      exact ha t
    · rw [neg_value]
      rwa [neg_value] at hb
  · exact descent_pos hv hs hε ⟨x,hx,h⟩

theorem strict_cost (h : Safe s) (hv : Round v) (hn : ∃ t ∈ Icc (0:ℝ) 1, v t ≠ 0) :
    0 < impact v + s*expense v := by
  obtain ⟨w,hw,_,hl⟩ := descent hv hn h.1 zero_lt_one
  exact (h.2 _ hw).trans_lt hl

end Strict
end Impact
