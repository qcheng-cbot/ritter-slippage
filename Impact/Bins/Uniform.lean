import Impact.Bins.Passage
/-! Uniformity over all normalized almost extremizers follows by
contradiction. The gap is positive but not quantified by a formula. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

variable {v : ℝ → ℝ} {ε η : ℝ}

theorem prep (hv : Scaled v) (hη : 0 < η) (hd : η < 1/20000)
    (hn : impact v+2*(threshold-η)*size v < 0) :
    ∃ w, Pair v w ∧ 0 ≤ value v threshold ∧ value v threshold ≤ 2*η := by
  have hl : 1/25 ≤ 2*(threshold-η) := by linarith only [hd,Witness.lower]
  have hi : size v/25 < -impact v := by
    linarith only [hn,mul_le_mul_of_nonneg_right hl (size_nn v)]
  obtain ⟨w,hw⟩ := reduce hv (floor_vol hv hi)
  refine ⟨w,hw,?_,?_⟩
  · linarith only [hw.cost.1,hw.cost.2,hw.vol.1]
  change impact v+threshold*(energy v+size v) ≤ 2*η
  rw [hv.eq]
  linarith only [hn,mul_le_mul_of_nonneg_left hv.le_one hη.le]

theorem uniform (N : ℕ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/20000 ∧ ∀ v, Scaled v →
      impact v+2*(threshold-η)*size v < 0 → Site v 1 N ε η := by
  by_contra! hf
  have bad (n : ℕ) : ∃ v w, Pair v w ∧ 0 ≤ value v threshold ∧
      value v threshold ≤ 2*step n ∧ ¬Site v 1 N ε (step n) := by
    obtain ⟨η,hη,hδ⟩ := exists_between (lt_min (step_pos n) (show (0:ℝ) < 1/20000 by norm_num))
    obtain ⟨hs,hd⟩ := lt_min_iff.mp hδ
    obtain ⟨v,hv,hn,hc⟩ := hf η hη hd
    obtain ⟨w,hw,hp,hq⟩ := prep hv hη hd hn
    exact ⟨v,w,hw,hp,by linarith only [hs,hq],fun h => hc (h.mono hs.le)⟩
  choose u x hu hp hq hf' using bad
  have ht : Tendsto (fun n => value (u n) threshold) atTop (𝓝 0) :=
    squeeze_zero hp hq (by simpa using step_lim.const_mul 2)
  obtain ⟨m,E,h⟩ := settle hu ht
  obtain ⟨n,hn⟩ := (h.finite hε N).exists
  exact hf' n hn

end Impact.Bins

