import Impact.Rate.Floor
/-! A diagonal contradiction turns the cluster estimate into a uniform
gap for every number of blocks. No monotonicity of that number is assumed. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax
open Strict FiniteRate

variable {M : ℕ} {v w : ℝ → ℝ} {a b c d : ℝ}

theorem reduced_sign (h : 0 ≤ a*b) (ha : Bins.Reduced a c) (hb : Bins.Reduced b d) :
    0 ≤ c*d := by
  rcases ha with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rcases hb with ⟨h2,h3⟩|⟨h2,h3⟩
  · exact mul_nonneg h0 h2
  · exact h.trans ((mul_le_mul_of_nonpos_right h1 (h2.trans h3)).trans
      (mul_le_mul_of_nonneg_left h2 h0))
  · exact h.trans ((mul_le_mul_of_nonpos_left h3 (h0.trans h1)).trans
      (mul_le_mul_of_nonneg_right h0 h2))
  exact mul_nonneg_of_nonpos_of_nonpos h1 h3

theorem transport (hv : Bins.Blocks v M) (he : ∀ᵐ t ∂μ, v t=w t) :
    Bins.Blocks w M := by
  obtain ⟨S,b,hS,hm,hs⟩ := hv
  refine ⟨S ∩ {t | v t=w t},b,hS.and he,hm.mono inter_subset_left,?_⟩
  rintro t ⟨ht,hx⟩ u ⟨hu,hy⟩ h
  change v t=w t at hx
  change v u=w u at hy
  rw [←hx,←hy]
  exact hs _ ht _ hu h

theorem blocks_scaled (hv : Bins.Blocks v M) (c : ℝ) : Bins.Blocks (Ritter.dilate c v) M := by
  obtain ⟨S,b,hS,hm,hs⟩ := hv
  refine ⟨S,b,hS,hm,fun t ht u hu h => ?_⟩
  unfold Ritter.dilate
  rw [mul_mul_mul_comm]
  exact mul_nonneg (by positivity) (hs _ ht _ hu h)

theorem shrink (hv : Bins.Blocks v M) (hp : Bins.Pair v w) : Bins.Blocks w M := by
  obtain ⟨S,b,hS,hm,hs⟩ := hv
  exact ⟨S,b,hS,hm,fun t ht u hu h =>
    reduced_sign (hs _ ht _ hu h) (hp.shrunk t) (hp.shrunk u)⟩

theorem unit_gap (hc : 0 < c) (hc' : c < 1/20000) (hM : 0 < M) :
    0 < c/power M ∧ c/power M ≤ c ∧ c/power M < 1/20000 := by
  have hh := div_le_self hc.le (power_ge hM)
  exact ⟨div_pos hc (power_pos hM),hh,hh.trans_lt hc'⟩

theorem scaled_gap :
    ∃ c : ℝ, 0 < c ∧ c < 1/20000 ∧ ∀ M : ℕ, 0 < M →
      ∀ v, Scaled v → Bins.Blocks v M →
      0 ≤ impact v+2*(threshold-c/power M)*Strict.size v := by
  by_contra! hf
  have bad (n : ℕ) : ∃ M : ℕ, ∃ v w, Bins.Pair v w ∧ 0 < M ∧ Bins.Blocks w M ∧
      0 ≤ value v threshold ∧ value v threshold ≤ 2*step n ∧
      excess w*power M ≤ 2*step n := by
    obtain ⟨c,hc,h'⟩ := exists_between (lt_min (step_pos n) (show (0:ℝ)<1/20000 by norm_num))
    obtain ⟨h1,h2⟩ := lt_min_iff.mp h'
    obtain ⟨M,hM,v,hs,hv,hx⟩ := hf c hc h2
    obtain ⟨h0,h3,h4⟩ := unit_gap hc h2 hM
    obtain ⟨w,hw,he,hh⟩ := Bins.prep hs h0 h4 hx
    refine ⟨M,v,w,hw,hM,shrink hv hw,he,by linarith only [hh,h1,h3],?_⟩
    have hp : excess w ≤ 2*step n/power M := by
      change value w threshold ≤ _
      rw [mul_div_assoc]
      linarith only [hw.cost.2,hw.vol.1,hh,div_le_div_of_nonneg_right h1.le (power_pos hM).le]
    exact (le_div_iff₀ (power_pos hM)).mp hp
  choose N u x hp hn hb h1 h2 h3 using bad
  have ht : Tendsto (fun n => value (u n) threshold) atTop (𝓝 0) :=
    squeeze_zero h1 h2 (by simpa using step_lim.const_mul 2)
  obtain ⟨m,E,h⟩ := Bins.settle hp ht
  obtain ⟨ε,hε,he⟩ := cluster_floor h
  have hl : Tendsto (fun n => 2*step n) tailFilter (𝓝 0) := by
    simpa using (step_lim.const_mul 2).mono_left (Ultrafilter.of_le _)
  obtain ⟨n,h4,h5⟩ := (he.and (hl.eventually (gt_mem_nhds hε))).exists
  exact (h4 _ (hn n) (hb n)).not_gt ((h3 n).trans_lt h5)

end Impact.Rate

