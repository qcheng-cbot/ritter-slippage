import Impact.Rate.Gate
/-! Gating may erase a trade and cannot reverse a block. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {M : ℕ} {z : Fin M → ℝ} {v : ℝ → ℝ} {t r : ℝ} {S : Set ℝ} {b : ℝ → Fin M}

theorem center_in (hr : 0 < r) (t : ℝ) : t ∈ Ioc (t-r/2) (t-r/2+r) :=
  ⟨by linarith,by linarith⟩

theorem stays (hS : ∀ᵐ u ∂μ, u ∈ S)
    (hl : ∀ r t, avoids z r t → ∀ u ∈ S ∩ Ioc t (t+r), ∀ w ∈ S ∩ Ioc t (t+r), b u=b w)
    (hr : 0 < r) (ht : t ∈ S) {P : ℝ → Prop} (hp : P 0)
    (hs : ∀ w ∈ S, b w=b t → P (v w))
    (hg : gate z r t ≠ 0) :
    ∀ᵐ u ∂volume.restrict (Ioc (t-r/2) (t-r/2+r)), P (clipTo unit v u) :=
  local_sign (t:=t-r/2) (r:=r) hS Subset.rfl hp
    (fun w hw => hs w hw.1 (hl r _ (gate_clear hr hg) _ hw _ ⟨ht,center_in hr t⟩))

theorem polished_sign (hS : ∀ᵐ u ∂μ, u ∈ S)
    (hl : ∀ r t, avoids z r t → ∀ u ∈ S ∩ Ioc t (t+r), ∀ w ∈ S ∩ Ioc t (t+r), b u=b w)
    (hr : 0 < r) (ht : t ∈ S) :
    ((∀ w ∈ S, b w=b t → 0 ≤ v w) → 0 ≤ polish z v r t) ∧
    ((∀ w ∈ S, b w=b t → v w ≤ 0) → polish z v r t ≤ 0) := by
  by_cases h : gate z r t=0
  · simp only [polish,h,zero_mul,le_refl,implies_true,and_self]
  have hn := gate_nn z r t
  refine ⟨fun hs => mul_nonneg hn (div_nonneg (integral_nonneg_of_ae ?_) hr.le),
    fun hs => mul_nonpos_of_nonneg_of_nonpos hn (div_nonpos_of_nonpos_of_nonneg
      (integral_nonpos_of_ae ?_) hr.le)⟩
  · exact stays (P:=fun y => 0 ≤ y) (v:=v) hS hl hr ht le_rfl hs h
  exact stays (P:=fun y => y ≤ 0) (v:=v) hS hl hr ht le_rfl hs h

theorem polish_blocks (hv : Bins.Blocks v M) :
    ∃ z : Fin M → ℝ, ∀ r, 0 < r → Bins.Blocks (polish z v r) M := by
  obtain ⟨S,b,z,hS,hm,hs,hl⟩ := partition hv
  refine ⟨z,fun r hr => ⟨S,b,hS,hm,fun t ht u hu he => ?_⟩⟩
  have h1 := polished_sign (v:=v) hS hl hr ht
  have h2 := polished_sign (v:=v) hS hl hr hu
  rw [←he] at h2
  by_cases h : ∀ w ∈ S, b w=b t → 0 ≤ v w
  · exact mul_nonneg (h1.1 h) (h2.1 h)
  push_neg at h
  obtain ⟨w,hw,he',hn⟩ := h
  have hh : ∀ y ∈ S, b y=b t → v y ≤ 0 :=
    fun y hy hb => nonpos_of_mul_nonneg_right (hs _ hw _ hy (he'.trans hb.symm)) hn
  exact mul_nonneg_of_nonpos_of_nonpos (h1.2 hh) (h2.2 hh)

end Impact.Rate

