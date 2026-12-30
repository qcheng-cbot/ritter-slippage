import Impact.Clock.Cusp
/-! Statements of the clock law and terminal expansion. Equality of the
control with the continuous representative is only almost everywhere. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

variable {m : ℝ → Mix} {M : ℝ}

theorem conservation (hm : Schedule M m) (hb : 0 < B m)
    (hz : I m + threshold*(A m+B m) = 0) :
    ∃ L, Proper m L ∧ (∀ t ∈ Icc (0:ℝ) 1,
      IsLeast (Set.range (H (past (Z m) t+L) (future (X m) t)))
        ((flux m t + 3*I m)/4)) ∧
      |past (Z m) 1+L| = threshold*(1+Real.sqrt (6*B m)) := by
  obtain ⟨L,hl⟩ := support hm hz
  obtain ⟨r,h⟩ := anchor hm hb hz hl
  refine ⟨L,hl,fun t ht => ?_,?_⟩
  · obtain ⟨a,_,ha,he⟩ := global_min hm hl ht
    rw [←law hm hz (hm.optimal_scale hb hz.le) hl ht,mul_div_cancel_left₀ _ (by norm_num),← he]
    rw [forward,backward,clip_eq ht] at ha ⊢
    refine ⟨⟨a,rfl⟩,?_⟩
    rintro _ ⟨z,rfl⟩
    exact ha z
  have hx := h.field
  rw [forward,clip_eq (right_mem_Icc.mpr zero_le_one)] at hx
  exact hx

theorem terminal (hm : Schedule M m) (hb : 0 < B m)
    (hz : I m + threshold*(A m+B m) = 0) :
    ∃ (r δ C : ℝ) (f : ℝ → ℝ), r ≠ 0 ∧ 2*r^4 = 3*B m ∧
      0 < δ ∧ δ ≤ 1/2 ∧ 0 < C ∧ ContinuousOn f (Icc (1-δ) 1) ∧ f 1 = r ∧
      (∀ᵐ t ∂μ, t ∈ Icc (1-δ) 1 → Single (m t) ∧ Z m t = f t ∧ X m t = billRate (f t)) ∧
      (∀ t ∈ Icc (1-δ) 1, 0 < r*f t ∧
        |billRate (f t) - billRate r + r/(3*threshold)*(1-t)^(3/4:ℝ)| ≤ C*(1-t)) ∧
      Tendsto (fun t => (billRate r-billRate (f t))/(1-t)^(3/4:ℝ))
        (𝓝[<] 1) (𝓝 (r/(3*threshold))) ∧
      Tendsto (fun t => (|r| - |f t|)/(1-t)^(3/4:ℝ)) (𝓝[<] 1) (𝓝 (1/(6*threshold))) := by
  obtain ⟨L,hl⟩ := support hm hz
  obtain ⟨r,h⟩ := anchor hm hb hz hl
  obtain ⟨δ,hd,hd',hg⟩ := h.onset
  obtain ⟨f,hf⟩ := branch h
  have hv (t : ℝ) (ht : t ∈ Icc (1-δ) 1) := hf t (hg t ht).mem
  have hc := h.continuous hg hv
  have he := h.at_one (hf 1 (right_mem_Icc.mpr zero_le_one))
  have hs (t : ℝ) (ht : t ∈ Icc (1-δ) 1) := (h.signed (hg t ht) (hv t ht)).1
  have hx (t : ℝ) (ht : t ∈ Icc (1-δ) 1) := h.rate (hg t ht) (hv t ht)
  have hu := rate_limit (x:=fun t => billRate (f t)) (b:=r/(3*threshold))
    (C:=residue M r) hd (by intro t ht;simp only [he];exact hx t ht)
  simp only [he] at hu
  refine ⟨r,δ,residue M r,f,h.ne,h.amount,hd,hd',h.pos.1,hc,he,?_,
    fun t ht => ⟨hs t ht,hx t ht⟩,hu,cusp hd hc hs he h.ne hu⟩
  filter_upwards [hl] with t ht hu
  obtain ⟨hs',hx',hz'⟩ := h.single (hg t hu) ht
  have he' := h.unique (hg t hu) (hv t hu) hz'
  exact ⟨hs',he',by rw [hx',he']⟩

end Impact.Clock
