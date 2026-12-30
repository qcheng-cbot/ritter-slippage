import Impact.Relax.Averages
import Impact.Quotient
/-! Every bounded schedule of mixtures obeys the original threshold.
Equality with nonzero volume forces the scale calibration. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax


namespace Schedule
variable {M : ℝ} {m : ℝ → Mix}

theorem scale_safe (h : Schedule M m) {k : ℝ} (hk : 0 ≤ k) :
    0 ≤ k*I m + threshold*(k^2*A m+B m) := by
  let c := (1*M^2+1*M^2)*(1*M+1*M)+(A m+B m)
  have ht : Tendsto (fun n => (k*I m + threshold*(k^2*A m+B m)) + k*(c*F (2*step n)))
      atTop (𝓝 (k*I m + threshold*(k^2*A m+B m))) := by
    simpa using ((F_lim.const_mul c).const_mul k).const_add (k*I m + threshold*(k^2*A m+B m))
  apply ge_of_tendsto' ht
  intro n
  let p := equal (n+1) n.succ_pos
  have hp : p.Mesh (step n) := by simpa [step,p] using equal_mesh n.succ_pos
  obtain ⟨w,hw,ha,hb,he⟩ := h.table p hp
  change |I m - p.J w| ≤ c*F (2*step n) at he
  have hh := p.price_bound w (p.price_lower w hw) k hk
  rw [hb] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (abs_le.mp he).1 hk,
    mul_le_mul_of_nonneg_left ha (mul_nonneg threshold_nn (sq_nonneg k))]

theorem safe (h : Schedule M m) : 0 ≤ I m + threshold*(A m + B m) := by
  simpa using h.scale_safe (show (0:ℝ) ≤ 1 by norm_num)

theorem optimal_scale (h : Schedule M m) (hb : 0 < B m)
    (hz : I m + threshold*(A m+B m) ≤ 0) : A m = B m := by
  have ha : 0 ≤ A m := unit.mass_nn (fun t _ => (m t).an)
  let a := A m
  let b := B m
  have hn : 0 < 2*a+b := add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) ha) hb
  let k := (a+2*b)/(2*a+b)
  have hk : 0 ≤ k := div_nonneg (add_nonneg ha (mul_nonneg (by norm_num) hb.le)) hn.le
  have he : 0 ≤ threshold * (k^2*a+b-k*(a+b)) := by
    unfold a b
    linarith only [mul_nonpos_of_nonneg_of_nonpos hk hz,h.scale_safe hk]
  have hid : k^2*a+b-k*(a+b) = -(a-b)^2*(a+b)/(2*a+b)^2 := by
    have hk' : k*(2*a+b) = a+2*b := div_mul_cancel₀ _ hn.ne'
    rw [eq_div_iff (pow_pos hn 2).ne']
    linear_combination (a*(k*(2*a+b)+(a+2*b)) - (a+b)*(2*a+b))*hk'
  rw [hid] at he
  by_contra hne
  exact he.not_gt (mul_neg_of_pos_of_neg Ritter.strict_pos
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (add_pos_of_nonneg_of_pos ha hb))
      (pow_pos hn _)))

end Schedule
end Impact.Relax
