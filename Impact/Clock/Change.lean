import Impact.Clock.Split
/-! Change of variables, ignoring the single join. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

variable {c e t : ℝ}

theorem image (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) :
    warp c e '' unit.dom = unit.dom := by
  have h0 : warp c e 0 = 0 := by rw [warp_left hc.1,mul_zero]
  have h1 : warp c e 1 = 1 := by rw [warp,min_eq_right hc.2];ring
  have hm := warp_mono hc he
  have hw : Continuous (warp c e) := by unfold warp;fun_prop
  change warp c e '' Ioc 0 1 = Ioc 0 1
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨h0.symm.trans_lt (hm hu.1),(hm.monotone hu.2).trans_eq h1⟩
  · rintro ⟨h,h'⟩
    obtain ⟨u,hu,rfl⟩ := intermediate_value_Icc zero_le_one hw.continuousOn
      (show x ∈ Icc (warp c e 0) (warp c e 1) from ⟨h0.trans_le h.le,h'.trans_eq h1.symm⟩)
    exact ⟨u,⟨hm.lt_iff_lt.mp (h0.trans_lt h),hu.2⟩,rfl⟩

theorem warp_deriv (e : ℝ) (ht : t ≠ c) :
    HasDerivAt (warp c e) (slope c e t) t := by
  rcases lt_or_gt_of_ne ht with ht|ht
  · rw [slope,front,if_pos ht.le]
    apply HasDerivAt.congr_of_eventuallyEq (f:=fun x => modulate (1-c) e*x)
    · simpa using (hasDerivAt_id' t).const_mul (modulate (1-c) e)
    · filter_upwards [gt_mem_nhds ht] with x hx using warp_left (le_of_lt hx)
  · rw [slope,front,if_neg (not_le.mpr ht),zero_sub]
    apply HasDerivAt.congr_of_eventuallyEq (f:=fun x => modulate (-c) e*x+e*c)
    · simpa using ((hasDerivAt_id' t).const_mul (modulate (-c) e)).add_const (e*c)
    · filter_upwards [lt_mem_nhds ht] with x hx using warp_right (le_of_lt hx)

theorem ignore_point (b : ℝ) : (unit.dom \ {b} : Set ℝ) =ᵐ[volume] unit.dom := by
  have ht : ∀ᵐ x : ℝ ∂volume, x ≠ b := by
    rw [ae_iff]
    simp
  filter_upwards [ht] with x hx
  apply propext
  change x ∈ (unit.dom \ {b} : Set ℝ) ↔ x ∈ unit.dom
  simp [hx]

theorem subst (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) (g : ℝ → ℝ) :
    (∫ x, g x ∂μ) = ∫ t, slope c e t * g (warp c e t) ∂μ := by
  have hd : ∀ x ∈ unit.dom \ {c}, HasDerivWithinAt (warp c e) (slope c e x) (unit.dom \ {c}) x :=
    fun x hx => (warp_deriv e (show x ≠ c from hx.2)).hasDerivWithinAt
  have hh := integral_image_eq_integral_abs_deriv_smul (unit.meas.diff (measurableSet_singleton c))
    hd (warp_mono hc he).injective.injOn g
  rw [Set.image_diff (warp_mono hc he).injective,image hc he,Set.image_singleton,
    setIntegral_congr_set (μ:=volume) (ignore_point _),
    setIntegral_congr_set (μ:=volume) (ignore_point _)] at hh
  simpa only [smul_eq_mul,abs_of_pos (slope_pos hc he _)] using hh

end Impact.Clock
