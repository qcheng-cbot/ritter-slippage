import Impact.Rate.Words
/-! The last point at which a given reading length is possible
is a null exception. Elsewhere the omitted letter fixes the sign. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {M : ℕ} {v : ℝ → ℝ} {f : Fin M → Bool} {u t : ℝ}

theorem no_last (b : ℝ → Fin M) :
    ∀ᵐ t ∂μ, ¬(∀ u, t < u → b t < b u) := by
  have ha : ∀ᵐ t ∂μ, ∀ i, ¬(b t=i ∧ ∀ u, t < u → b t < b u) := by
    apply ae_all_iff.mpr
    intro i
    have hs : Set.Subsingleton {t | b t=i ∧ ∀ u, t < u → b t < b u} := by
      rintro t ⟨ht,ht'⟩ u ⟨hu,hu'⟩
      rcases lt_trichotomy t u with h|h|h
      · exact ((ht' u h).ne (ht.trans hu.symm)).elim
      · exact h
      exact ((hu' t h).ne (hu.trans ht.symm)).elim
    rw [ae_iff]
    simp only [not_not]
    exact hs.measure_zero μ
  exact ha.mono fun t ht h => ht (b t) ⟨rfl,h⟩

theorem missed {i : Fin M} (ht : ¬letter f v i t) (hu : ¬letter f v i u) :
    0 ≤ v t*v u := by
  by_cases h : f i = true
  · exact mul_nonneg_of_nonpos_of_nonpos
      (not_lt.mp fun h' => ht ⟨i.isLt,by simpa only [if_pos h] using h'⟩)
      (not_lt.mp fun h' => hu ⟨i.isLt,by simpa only [if_pos h] using h'⟩)
  exact mul_nonneg (not_lt.mp fun h' => ht ⟨i.isLt,by simpa only [if_neg h] using h'⟩)
    (not_lt.mp fun h' => hu ⟨i.isLt,by simpa only [if_neg h] using h'⟩)

theorem missing_blocks (h : ¬Bins.Patterns v M) : Bins.Blocks v M := by
  unfold Bins.Patterns at h
  push_neg at h
  obtain ⟨S,hS,f,hf⟩ := h
  have hh : ∀ t, ¬prefixAt S v f t M := by
    intro t ht
    obtain ⟨p,hp,ht⟩ := ht.done
    obtain ⟨i,hi⟩ := hf p hp
    exact hi (ht i).1 (ht i).2.1 (ht i).2.2
  obtain ⟨b,hm,he⟩ := reading hh
  have ht : ∀ᵐ t ∂μ, ¬letter f v (b t) t := by
    have hu : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
    filter_upwards [no_last b,hS,ae_restrict_mem unit.meas,ae_restrict_of_ae hu]
      with t hn hs ht h1
    exact fun hl => hn (he t ⟨ht.1,lt_of_le_of_ne ht.2 h1⟩ hs hl)
  refine ⟨{t | ¬letter f v (b t) t},b,ht,hm.monotoneOn _,fun t hx u hy he => ?_⟩
  change ¬letter f v (b t) t at hx
  rw [he] at hx
  exact missed (i:=b u) hx hy

end Impact.Rate

