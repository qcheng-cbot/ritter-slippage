import Impact.Rate.Primitive
/-! On a fixed band, the exact weak limit controls every long average. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {v f : ℝ → ℝ} {x : ℕ → ℝ → ℝ} {I : Cell} {C D t b m r : ℝ}

theorem mean_bound (hm : 0 < m) (hr : 0 < r)
    (hf : ∀ᵐ t : ℝ, t ∈ I.dom → |f t| ≤ m/16) (t : ℝ) :
    |box (clipTo I f) r t| ≤ (m/16)*r := by
  have ht : ∀ᵐ u : ℝ, u ∈ uIoc t (t+r) → ‖clipTo I f u‖ ≤ m/16 := by
    filter_upwards [hf] with u hu
    intro _
    rw [Real.norm_eq_abs,clipTo]
    by_cases h : u ∈ I.dom
    · rw [indicator_of_mem h];exact hu h
    rw [indicator_of_notMem h,abs_zero]
    positivity
  rw [box_int hr.le,←Real.norm_eq_abs]
  simpa only [add_sub_cancel_left,abs_of_pos hr] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae ht

theorem large_avg (hv : Nice v) (hf : Nice f) (hi : I.dom ⊆ unit.dom)
    (hm : 0 < m) (hb : 0 < b) (hr : b ≤ r) (hr' : r ≤ 1)
    (hx : ∀ᵐ t : ℝ, t ∈ I.dom → |f t| ≤ m/16)
    (hp : ∀ t ∈ Icc (-1:ℝ) 2, |prim (defect I v f) t| ≤ m*b/32) (t : ℝ) :
    |avg (clipTo I v) r t| ≤ m/8 := by
  have hr0 := hb.trans_le hr
  have hv' := clipped_held hv hi
  have hf' := clipped_held hf hi
  rw [avg,abs_div,abs_of_pos hr0,div_le_iff₀ hr0]
  by_cases ht : t ∈ Icc (-r) 1
  · have h0 := hp t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h1 := hp (t+r) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h2 := abs_sub _ _ |>.trans (add_le_add h1 h0)
    have he : defect I v f = fun y => clipTo I v y-clipTo I f y := by
      ext y;unfold defect clipTo indicator
      split <;> simp
    have hp' := (hv.sub hf).ind I.meas
    have hs : prim (defect I v f) (t+r)-prim (defect I v f) t =
        box (clipTo I v) r t - box (clipTo I f) r t := by
      rw [prim_sub (show Nice (defect I v f) from hp'),he,intervalIntegral.integral_sub
        hv'.ig.intervalIntegrable hf'.ig.intervalIntegrable,box_int hr0.le,box_int hr0.le]
    rw [hs] at h2
    linarith only [h2,abs_sub_abs_le_abs_sub (box (clipTo I v) r t) (box (clipTo I f) r t),
      mean_bound hm hr0 hx t,mul_le_mul_of_nonneg_left hr hm.le]
  rw [hv'.box_out ht,abs_zero]
  positivity

theorem long_band (h : Trace x f) (hx : ∀ n, Relax.Field C (x n)) (hf : Relax.Field D f)
    (hi : I.dom ⊆ unit.dom) (hm : 0 < m) (hb : 0 < b)
    (hb' : 2*b ≤ I.len) (hu : ∀ᵐ t : ℝ, t ∈ I.dom → |f t| ≤ m/16) :
    ∀ᶠ n in tailFilter, ∀ r ∈ Icc b (2*b),
      Moving.sq (avg (clipTo I (x n)) r) ≤ level I m/4 := by
  have hw : I.len ≤ 1 := by
    have hh : 0 < I.b ∧ I.b ≤ 1 := hi (show I.b ∈ I.dom from ⟨I.lt,le_rfl⟩)
    have ha : 0 ≤ I.a := by
      by_contra! he
      have hg : 0 < (0:ℝ) := (hi (show (0:ℝ) ∈ I.dom from ⟨he,hh.1.le⟩)).1
      exact lt_irrefl _ hg
    exact (sub_le_self _ ha).trans hh.2
  filter_upwards [prim_uniform h hx hf hi (show 0 < m*b/32 by positivity)] with n hn
  intro r hr
  have hv : Nice (x n) := ⟨_,hx n⟩
  exact long_upper hv hi (hb.trans_le hr.1) (hr.2.trans hb')
    (large_avg hv ⟨_,hf⟩ hi hm hb hr.1 (hr.2.trans (hb'.trans hw)) hu hn)

end Impact.Rate

