import Impact.Rate.Mass
import Impact.Bins.Blocks
/-! A one-sided block decomposition has at most M edges. Null-set
exceptions and pauses in trading are allowed. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {M : ℕ} {v : ℝ → ℝ} {r t : ℝ} {I : Cell}

def avoids (z : Fin M → ℝ) (r t : ℝ) := ∀ i, t ∉ Icc (z i-r) (z i)

theorem partition (hv : Bins.Blocks v M) :
    ∃ (S : Set ℝ) (b : ℝ → Fin M) (z : Fin M → ℝ), (∀ᵐ u ∂μ, u ∈ S) ∧
      MonotoneOn b S ∧ (∀ t ∈ S, ∀ u ∈ S, b t = b u → 0 ≤ v t*v u) ∧
      ∀ r t, avoids z r t → ∀ u ∈ S ∩ Ioc t (t+r), ∀ w ∈ S ∩ Ioc t (t+r), b u=b w := by
  obtain ⟨S,b,hS,hm,hs⟩ := hv
  let U i := {u | u ∈ S ∧ b u ≤ i}
  let z i := sSup (U i)
  refine ⟨S,b,z,hS,hm,hs,fun r t he => ?_⟩
  have hl {u w : ℝ} (hu : u ∈ S ∩ Ioc t (t+r)) (hw : w ∈ S ∩ Ioc t (t+r)) :
      b u ≤ b w := by
    by_contra! h
    have hw' : w ∈ U (b w) := ⟨hw.1,le_rfl⟩
    have h1 : u ∈ upperBounds (U (b w)) := by
      rintro x ⟨hx,hx'⟩
      by_contra! hh
      exact (not_le.mpr h) ((hm hu.1 hx hh.le).trans hx')
    have h2 : z (b w) ≤ u := csSup_le ⟨w,hw'⟩ h1
    have h3 : w ≤ z (b w) := le_csSup ⟨u,h1⟩ hw'
    exact he (b w) ⟨sub_le_iff_le_add.mpr (h2.trans hu.2.2),hw.2.1.le.trans h3⟩
  exact fun _ hu _ hw => (hl hu hw).antisymm (hl hw hu)

theorem boundaries (hv : Bins.Blocks v M) :
    ∃ (S : Set ℝ) (z : Fin M → ℝ), (∀ᵐ u ∂μ, u ∈ S) ∧
      ∀ r t, avoids z r t → (∀ u ∈ S ∩ Ioc t (t+r), 0 ≤ v u) ∨
        (∀ u ∈ S ∩ Ioc t (t+r), v u ≤ 0) := by
  obtain ⟨S,b,z,hS,_,hs,hl⟩ := partition hv
  refine ⟨S,z,hS,fun r t he => ?_⟩
  by_cases h : ∀ u ∈ S ∩ Ioc t (t+r), 0 ≤ v u
  · exact Or.inl h
  push_neg at h
  obtain ⟨u,hu,hn⟩ := h
  right
  intro w hw
  exact nonpos_of_mul_nonneg_right (hs _ hu.1 _ hw.1 (hl r t he _ hu _ hw)) hn

theorem local_sign {S : Set ℝ} (hS : ∀ᵐ u ∂μ, u ∈ S) (hi : I.dom ⊆ unit.dom)
    {P : ℝ → Prop} (hp : P 0) (hs : ∀ u ∈ S ∩ Ioc t (t+r), P (v u)) :
    ∀ᵐ u ∂volume.restrict (Ioc t (t+r)), P (clipTo I v u) := by
  have hk := (ae_restrict_iff' unit.meas).mp hS
  filter_upwards [ae_restrict_of_ae hk,ae_restrict_mem measurableSet_Ioc] with u hu ht
  by_cases hh : u ∈ I.dom
  · rw [clipTo,indicator_of_mem hh]
    exact hs _ ⟨hu (hi hh),ht⟩
  rw [clipTo,indicator_of_notMem hh]
  exact hp

theorem unsigned {f : ℝ → ℝ} (hr : 0 < r) (hs :
    (∀ᵐ u ∂volume.restrict (Ioc t (t+r)), 0 ≤ f u) ∨
    (∀ᵐ u ∂volume.restrict (Ioc t (t+r)), f u ≤ 0)) :
    avg (mag f) r t = |avg f r t| := by
  rw [avg,avg,abs_div,abs_of_pos hr]
  unfold box mag
  rcases hs with h|h
  · rw [abs_of_nonneg (integral_nonneg_of_ae h)]
    exact congrArg (· / r) (integral_congr_ae (h.mono fun _ hu => abs_of_nonneg hu))
  have he : (∫ u in Ioc t (t+r), |f u|) = ∫ u in Ioc t (t+r), -f u :=
    integral_congr_ae (h.mono fun _ hu => abs_of_nonpos hu)
  rw [he,integral_neg,abs_of_nonpos (integral_nonpos_of_ae h)]

theorem on_block (hv : Bins.Blocks v M) (hi : I.dom ⊆ unit.dom) :
    ∃ z : Fin M → ℝ, ∀ r t, 0 < r → avoids z r t →
      avg (mag (clipTo I v)) r t = |avg (clipTo I v) r t| := by
  obtain ⟨S,z,hS,hs⟩ := boundaries hv
  refine ⟨z,fun r t hr he => unsigned (f:=clipTo I v) (t:=t) hr ?_⟩
  rcases hs r t he with h|h
  · exact Or.inl (local_sign (P:=fun x => 0 ≤ x) (v:=v) (t:=t) (r:=r) hS hi le_rfl h)
  exact Or.inr (local_sign (P:=fun x => x ≤ 0) (v:=v) (t:=t) (r:=r) hS hi le_rfl h)

end Impact.Rate

