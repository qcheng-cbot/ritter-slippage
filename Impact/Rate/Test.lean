import Impact.Rate.Offset
/-! The scale test for any bounded, measurable zero-volume strategy. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {v : ℝ → ℝ} {a b d k L : ℝ} {I : Cell}

theorem residue_nice (hm : Relax.Field 512 v) (d k : ℝ) :
    Nice (offset d v) ∧ Nice (residue d k v) := by
  have h : Nice (offset d v) :=
    (show Nice (drive v) from ⟨_,root_bound hm⟩).sub (Nice.const d)
  exact ⟨h,h.sub ((Nice.const k).mul ⟨_,hm⟩)⟩

theorem sq_clip (I : Cell) (v : ℝ → ℝ) :
    Moving.sq (clipTo I v) = I.mass (fun t => v t^2) := by
  rw [Cell.mass,←integral_indicator I.meas,Moving.sq]
  apply integral_congr_ae
  filter_upwards with t
  unfold clipTo indicator
  split
  · rfl
  norm_num

theorem test (hm : Relax.Field 512 v) (hb : unit.mass v=0) (he : 0 ≤ excess v)
    (hi : Interior I b) (ha : 0 < a) (hab : a ≤ b) (d : ℝ) (hk : 0 < k) (hL : 0 ≤ L)
    (hl : ∀ h ∈ Icc a (2*a), L ≤ Moving.sq (avg (clipTo I v) h))
    (hu : ∀ h ∈ Icc b (2*b), Moving.sq (avg (clipTo I v) h) ≤ L/4) :
    (coeff*k/2)^2 * L ≤ 13*((coeff^2*k)*(16*excess v*a^(-3/4:ℝ)+4*penalty d*b^(1/4:ℝ))
      + 2*total*I.mass (fun t => residue d k v t ^ 2)) := by
  have hv : Nice v := ⟨_,hm⟩
  obtain ⟨hg,hw⟩ := residue_nice hm d k
  have hr : ∀ t, clipTo I (residue d k v) t = clipTo I (offset d v) t - k*clipTo I v t :=
    cut_linear (fun _ => rfl) I
  have hm' : ∀ h ∈ Ioc a b, Interior I h :=
    fun _ hh => hi.mono (ha.trans hh.1) hh.2
  have ht := probe (hi.held hv) (hi.held hw) ha hab hk (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) he)
    (penalty_pos d).le hr (fun h h' => ⟨(hm' h h').translated hv,(hm' h h').translated hg,
      (hm' h h').translated hw,edge_cost hm hb (hm' h h') d⟩) hL hl (by positivity : 0 ≤ L/4) hu
  rw [sq_clip] at ht
  linarith only [ht]

end Impact.Rate

