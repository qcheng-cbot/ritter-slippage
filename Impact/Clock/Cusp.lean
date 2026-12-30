import Impact.Clock.Branch
/-! The leading coefficient in the magnitude of the root speed
is independent of the optimizer. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice
variable {m : ℝ → Mix} {M L r a z : ℝ} {f : ℝ → ℝ}

theorem rate_limit {x : ℝ → ℝ} {b C : ℝ} (e : 0 < a)
    (he : ∀ t ∈ Icc (1-a) 1, |x t - x 1 + b*(1-t)^(3/4:ℝ)| ≤ C*(1-t)) :
    Tendsto (fun t => (x 1-x t)/(1-t)^(3/4:ℝ)) (𝓝[<] 1) (𝓝 b) := by
  have ht : Continuous (fun t : ℝ => C * (1-t)^(1/4:ℝ)) :=
    continuous_const.mul ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).comp
      (continuous_const.sub continuous_id))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => 0)
    (h:=fun t => C*(1-t)^(1/4:ℝ)) tendsto_const_nhds ?_
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  · simpa [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)] using
      (ht.continuousWithinAt (s:=Iio 1) (x:=1)).tendsto
  filter_upwards [Ico_mem_nhdsLT (show 1-a < 1 by linarith)] with t hu
  have hp := sub_pos.mpr hu.2
  have hw := Real.rpow_pos_of_pos hp (3/4)
  simp only [Real.dist_eq]
  rw [div_sub' hw.ne',abs_div,abs_of_pos hw,div_le_iff₀ hw,mul_assoc,←Real.rpow_add hp,
    show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one,abs_sub_comm,
    show (1-t)^(3/4:ℝ)*b-(x 1-x t) = x t-x 1+b*(1-t)^(3/4:ℝ) by ring]
  exact he t ⟨hu.1,hu.2.le⟩

theorem root_factor (h : 0 < r*z) :
    (billRate r - billRate z) * (r / (|r| *(|r| + |z|))) = |r| - |z| := by
  rcases mul_pos_iff.mp h with ⟨hr,hz⟩|⟨hr,hz⟩
  · rw [billRate,billRate,abs_of_pos hr,abs_of_pos hz];field_simp;ring
  have hp := neg_pos.mpr hr
  have hq := neg_pos.mpr hz
  rw [billRate,billRate,abs_of_neg hr,abs_of_neg hz];field_simp [hr.ne];ring

theorem cusp (ha : 0 < a) (hc : ContinuousOn f (Icc (1-a) 1))
    (hp : ∀ t ∈ Icc (1-a) 1, 0 < r*f t)
    (hr : f 1 = r) (hr' : r ≠ 0)
    (hl : Tendsto (fun t => (billRate r-billRate (f t))/(1-t)^(3/4:ℝ))
      (𝓝[<] 1) (𝓝 (r/(3*threshold)))) :
    Tendsto (fun t => (|r| - |f t|)/(1-t)^(3/4:ℝ)) (𝓝[<] 1)
      (𝓝 (1/(6*threshold))) := by
  have hk : 1-a < 1 := sub_lt_self _ ha
  have hx : Tendsto f (𝓝[<] 1) (𝓝 r) := hr ▸
    (hc 1 (right_mem_Icc.mpr hk.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hk))
  have hy := abs_pos.mpr hr'
  have hg : Tendsto (fun t => r / (|r| *(|r| + |f t|))) (𝓝[<] 1) (𝓝 (r / (|r| *(|r| + |r|)))) :=
    tendsto_const_nhds.div ((hx.abs.const_add _).const_mul _) (by positivity)
  have he : r/(3*threshold)*(r/(|r| *(|r| + |r|))) = 1/(6*threshold) := by
    have hs := Ritter.strict_pos
    rw [show |r| *(|r| + |r|) = 2*r^2 by nlinarith [sq_abs r]]
    field_simp
    ring
  have hh := hl.mul hg
  rw [he] at hh
  apply hh.congr'
  filter_upwards [Icc_mem_nhdsLT hk] with t ht
  rw [div_mul_eq_mul_div,root_factor (hp t ht)]

end Impact.Clock
