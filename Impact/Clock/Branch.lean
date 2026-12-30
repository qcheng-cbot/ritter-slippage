import Impact.Clock.Expansion
/-! Choosing the continuous representative of the terminal arc. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice
variable {m : ℝ → Mix} {M L r t u z v : ℝ}

def Win (m : ℝ → Mix) (L t z : ℝ) :=
  Wins (past (Z m) t+L) (future (X m) t) z

theorem branch (h : Anchor m M L r) :
    ∃ f : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 1, Win m L t (f t) := by
  have hex (t : ℝ) : ∃ z, t ∈ Icc (0:ℝ) 1 → Win m L t z := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨z,_,hz,_⟩ := global_min h.legal h.minimum ht
      rw [forward,backward,clip_eq ht] at hz
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun he => False.elim (ht he)⟩
  exact Classical.axiomOfChoice hex

def variation (m : ℝ → Mix) (L r t u : ℝ) :=
  (2*(2* |r|)+1)*(|forward m L t-forward m L u| + |backward m t-backward m u|)/
    (6*threshold*(|r|/2)^2)

theorem Anchor.compare (h : Anchor m M L r) (ht : EndZone M r t) (hu : EndZone M r u)
    (hz : Win m L t z) (hv : Win m L u v) : |v-z| ≤ variation m L r t u := by
  obtain ⟨p1,p2,p3⟩ := h.signed ht hz
  obtain ⟨q1,q2,q3⟩ := h.signed hu hv
  have same : 0 < z ↔ 0 < v := by
    rcases mul_pos_iff.mp p1 with hp|hp <;> rcases mul_pos_iff.mp q1 with hq|hq
    · exact iff_of_true hp.2 hq.2
    · linarith [hp.1,hq.1]
    · linarith [hp.1,hq.1]
    exact iff_of_false (not_lt.mpr hp.2.le) (not_lt.mpr hq.2.le)
  unfold Win at hz hv
  unfold variation
  rw [forward,forward,backward,backward,clip_eq ht.mem,clip_eq hu.mem]
  exact hz.same hv (half_pos (abs_pos.mpr h.ne)) p2.le q2.le p3 q3 same
    (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem Anchor.unique (h : Anchor m M L r) (ht : EndZone M r t)
    (hz : Win m L t z) (hv : Win m L t v) : v = z := by
  have hh := h.compare ht ht hz hv
  simp [variation] at hh
  exact sub_eq_zero.mp hh

theorem Anchor.continuous {S : Set ℝ} {f : ℝ → ℝ} (h : Anchor m M L r)
    (hs : ∀ t ∈ S, EndZone M r t) (hf : ∀ t ∈ S, Win m L t (f t)) :
    ContinuousOn f S := by
  have hy := cf h.legal L
  have hq := cb h.legal
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hl : Continuous (variation m L r t) := by unfold variation;fun_prop
  have he : variation m L r t t = 0 := by simp [variation]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => 0)
    (h:=variation m L r t) tendsto_const_nhds
  · simpa only [he] using (hl.continuousWithinAt (s:=S) (x:=t)).tendsto
  · exact Eventually.of_forall (fun _ => dist_nonneg)
  filter_upwards [self_mem_nhdsWithin] with u hu
  simpa only [Real.dist_eq] using h.compare (hs _ ht) (hs _ hu) (hf _ ht) (hf _ hu)

theorem Anchor.at_one (h : Anchor m M L r) (hz : Win m L 1 z) : z = r := by
  have hi := (h.close (right_mem_Icc.mpr zero_le_one) hz).2
  exact sub_eq_zero.mp (by simpa using hi)

end Impact.Clock
