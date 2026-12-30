import Impact.Threshold
/-!
Continuity and sign of the backward impact at an inventory maximum.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict
open Filter Topology

def future (v : ℝ → ℝ) (u : ℝ) := unit.mass fun t => G (t-u) * v t

theorem bounded {v : ℝ → ℝ} (hv : Continuous v) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ unit.closed, |v t| ≤ M := by
  obtain ⟨M,h⟩ := (isCompact_Icc : IsCompact unit.closed).exists_bound_of_continuousOn hv.continuousOn
  exact ⟨max 1 M,le_max_left _ _,fun t ht => (h t ht).trans (le_max_right _ _)⟩

theorem mul_on (d : Cell) {f v : ℝ → ℝ} (hf : IntegrableOn f d.dom) (hv : Continuous v) :
    IntegrableOn (fun t => f t * v t) d.dom := by
  have h : IntegrableOn f d.closed := (integrableOn_Icc_iff_integrableOn_Ioc).2 hf
  exact (h.mul_continuousOn hv.continuousOn isCompact_Icc).mono_set d.sub

theorem abs_mass {f : ℝ → ℝ} (d : Cell) : |d.mass f| ≤ d.mass (fun t => |f t|) :=
  abs_integral_le_integral_abs

theorem future_int {v : ℝ → ℝ} (hv : Continuous v) (u : ℝ) :
    IntegrableOn (fun t => G (t-u) * v t) unit.dom := mul_on unit (G_intR _ _) hv

theorem diff_kernel {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) (hw : w ≤ 1) :
    unit.mass (fun t => |G (t-u) - G (t-w)|) ≤ 2*F (w-u) := by
  let f := fun t => G (t-u)
  let g := fun t => G (t-w)
  let z := (Ioc (0:ℝ) w).indicator f
  have hf : IntegrableOn f unit.dom := G_intR _ _
  have hg : IntegrableOn g unit.dom := G_intR _ _
  have hz : IntegrableOn z unit.dom := hf.indicator measurableSet_Ioc
  have hm : unit.mass (fun t => |f t - g t|) = unit.mass (fun t => 2*z t - (f t - g t)) := by
    apply unit.mass_congr
    intro t ht
    rcases le_total t w with h'|h'
    · have he : z t = f t := indicator_of_mem (show t ∈ Ioc (0:ℝ) w from ⟨ht.1,h'⟩) f
      have h0 : g t = 0 := G_zero (sub_nonpos.mpr h')
      rw [he,h0,sub_zero,abs_of_nonneg (show 0 ≤ f t from G_nn _)]
      ring
    · rcases h'.eq_or_lt with e|e
      · subst t
        have he : z w = f w := indicator_of_mem (show w ∈ Ioc (0:ℝ) w from ⟨ht.1,le_rfl⟩) f
        have h0 : g w = 0 := G_zero (sub_nonpos.mpr le_rfl)
        rw [he,h0,sub_zero,abs_of_nonneg (show 0 ≤ f w from G_nn _)]
        ring
      · have he : z t = 0 := indicator_of_notMem (show t ∉ Ioc (0:ℝ) w from
            fun hh => e.not_ge hh.2) f
        have hfg : f t ≤ g t := G_anti (sub_pos.mpr e) (sub_le_sub_left h _)
        rw [he,abs_of_nonpos (sub_nonpos.mpr hfg)]
        ring
  have h1 : (∫ t in unit.dom, z t) = F (w-u) := by
    have hs : Ioc (0:ℝ) w ⊆ unit.dom := Ioc_subset_Ioc le_rfl hw
    unfold z f
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hs,
      ← intervalIntegral.integral_of_le (hu.trans h), intervalIntegral.integral_comp_sub_right,
      G_int,F_zero (sub_nonpos.mpr hu),sub_zero]
  have h2 : unit.mass g ≤ unit.mass f := by
    unfold f g
    rw [col,col,F_zero (sub_nonpos.mpr (show unit.a ≤ w from hu.trans h)),
      F_zero (sub_nonpos.mpr (show unit.a ≤ u from hu)),sub_zero,sub_zero]
    exact F_mono (sub_le_sub_left h _)
  change unit.mass (fun t => |f t - g t|) ≤ _
  rw [hm,Cell.mass,integral_sub (g:=fun t => f t - g t) (hz.const_mul _) (hf.sub hg),
    integral_const_mul,integral_sub hf hg,h1]
  unfold Cell.mass at h2
  linarith only [h2]

theorem future_step {v : ℝ → ℝ} (hv : Continuous v) {M : ℝ} (hm : 1 ≤ M)
    (hM : ∀ t ∈ unit.closed, |v t| ≤ M) {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) (hw : w ≤ 1) :
    |future v u - future v w| ≤ M * (2*F (w-u)) := by
  have hh := diff_kernel hu h hw
  unfold future Cell.mass
  rw [← integral_sub (future_int hv u) (future_int hv w)]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by linarith))
  rw [← unit.mass_mul]
  apply setIntegral_mono_on ((future_int hv u).sub (future_int hv w)).abs
    (((G_intR _ _).sub (G_intR _ _)).abs.const_mul _) unit.meas
  intro t ht
  simp only [Pi.sub_apply,← sub_mul,abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t (unit.sub ht)) (abs_nonneg _)

theorem future_cont {v : ℝ → ℝ} (hv : Continuous v) :
    ContinuousOn (future v) (Icc 0 1) := by
  obtain ⟨M,hm,hM⟩ := bounded hv
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  have hc : Continuous (fun x : ℝ => M * (2*F |x-t|)) := by fun_prop
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=t)) ε he
  refine ⟨δ,hd,fun x hx hxt => ?_⟩
  have hq := hδ hxt
  simp only [sub_self,abs_zero,F_zero le_rfl,mul_zero,Real.dist_eq,sub_zero] at hq
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ ((le_abs_self _).trans_lt hq)
  rcases le_total x t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact future_step hv hm hM hx.1 h ht.2
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact future_step hv hm hM ht.1 h hx.2

end Strict
end Impact
