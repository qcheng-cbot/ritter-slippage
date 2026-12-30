import Impact.Floor.Ending
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix}
variable {y q r : ℝ} {v : Mix}

theorem deep (hm : Minimum y q v) (hq : |q| ≤ 1/10^60) (hx : 1/10^20 ≤ v.x) :
    threshold+y ≤ -(2/10^22) := by
  have hp : (1/10^10:ℝ)^2 ≤ v.buy.p := by
    rw [Mix.x] at hx
    linarith only [hx,v.sell.pn]
  obtain ⟨hd,hb⟩ := arm v.buy v.buy_le hp (by norm_num)
  have hr : 0 < v.buy.z := by linarith
  have he := (hm.buy hd).cubic
  rw [abs_of_pos hr] at he
  have ht : (1/50:ℝ) ≤ threshold := by linarith only [Illustration.lower]
  have hk : (1/50:ℝ) * (1/10^10)^2 ≤ threshold*v.buy.z^2 :=
    mul_le_mul ht (pow_le_pow_left₀ (by norm_num) hb 2) (sq_nonneg _) threshold_nn
  by_contra! e
  linarith only [he,(abs_le.mp hq).1,hb,mul_le_mul_of_nonneg_right hk hr.le,
    mul_le_mul_of_nonneg_left e.le hr.le]

theorem test_buy (hy : threshold + y ≤ -(1/10^22)) (hq : |q| ≤ 1/10^60) :
    H y q (1/10^12) < -(1/10^47) := by
  rw [H,abs_of_pos (by norm_num : (0:ℝ) < 1/10^12)]
  linarith only [hy,(abs_le.mp hq).2,threshold_basic]

theorem forbid (hy : threshold + y ≤ -(1/10^22)) (hq : |q| ≤ 1/10^60)
    (hr : r ≤ 0) : -(1/10^47) ≤ H y q r := by
  have hq2 := pow_le_pow_left₀ (abs_nonneg q) hq 2
  rw [sq_abs] at hq2
  rw [H,abs_of_nonpos hr]
  have he : 1/50 ≤ threshold := by linarith only [Illustration.lower]
  linarith only [hq2,sq_nonneg (r/10+5*q),mul_nonneg threshold_nn (show 0 ≤ r^4 by positivity),
    mul_le_mul_of_nonneg_right (show y ≤ 0 by linarith only [hy,he]) (sq_nonneg r),
    mul_le_mul_of_nonneg_right he (sq_nonneg r),sq_nonneg r]

theorem regime (hm : Minimum y q v) (hy : threshold+y ≤ -(1/10^22))
    (hq : |q| ≤ 1/10^60) :
    v.buy.d=1 ∧ v.sell.d=0 ∧ 1/10^13 ≤ v.z ∧ v.x=v.z^2 ∧ Wins y q v.z := by
  have hb := test_buy hy hq
  have hs : v.sell.d=0 := by
    refine le_antisymm (le_of_not_gt (fun hd => ?_)) v.sell.dn
    exact hb.not_ge ((forbid hy hq (neg_nonpos.mpr v.sell.zn)).trans ((hm.sell hd) _))
  have hc : price y q v < 0 := (hm _).trans_lt (hb.trans (by norm_num))
  have hd := (mul_eq_zero.mp hm.tight.2.2).resolve_right (neg_ne_zero.mpr hc.ne)
  have he : v.buy.d = 1 := by linarith
  have hz : v.z = v.buy.z := by simp [Mix.z,Side.q,hs,he]
  have hw : Wins y q v.z := hz.symm ▸ hm.buy (by rw [he];norm_num)
  have hu : 0 < v.z := by
    by_contra! hr
    exact hb.not_ge ((forbid hy hq hr).trans (hw _))
  refine ⟨he,hs,?_,by simp [hz,Mix.x,Side.p,he,hs],hw⟩
  by_contra! ht
  linarith only [hw.curve hu,hy,
    mul_le_mul threshold_basic (pow_le_pow_left₀ hu.le ht.le 2)
      (sq_nonneg _) (by norm_num)]

end Impact.Floor
