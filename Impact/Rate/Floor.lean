import Impact.Rate.Scaling
/-! Uniform lower bound along an extremizing cluster. The order of
the choices of cell, outer radius and inner radius matters. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {M : ℕ} {k y d H ρ r a : ℝ} {I : Cell} {v : ℝ → ℝ}
    {x u : ℕ → ℝ → ℝ} {m : ℝ → Mix} {E : ℝ → ℝ}

theorem small_product (ha : 0 < a) (b : ℝ) : ∃ t : ℝ, 0 < t ∧ b*t < a := by
  have hh : Tendsto (fun n => b*step n) atTop (𝓝 0) := by simpa using step_lim.const_mul b
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds ha)).exists
  exact ⟨_,step_pos n,hn⟩

theorem radius (ha : 0 < a) (b : ℝ) (hl : 0 < I.a) (hu : I.b ≤ 1) :
    ∃ H, Interior I H ∧ 2*H ≤ I.len ∧ b*H^(1/4:ℝ) < a := by
  have hh : Tendsto (fun n => b*(step n)^(1/4:ℝ)) atTop (𝓝 0) := by
    have ht := ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4)).tendsto 0).comp step_lim
    simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero,Function.comp_def] using ht.const_mul b
  obtain ⟨n,h0,h1,h2⟩ := ((hh.eventually (gt_mem_nhds ha)).and
    ((step_lim.eventually (gt_mem_nhds hl)).and
      (step_lim.eventually (gt_mem_nhds (half_pos I.pos))))).exists
  exact ⟨_,⟨step_pos n,le_of_lt h1,hu⟩,by linarith only [show step n < I.len/2 from h2],h0⟩

theorem Supply.floor (s : Supply x k d y) (hk : 0 < k) (hy : 0 < y)
    (hm : ∀ n, Relax.Field 512 (x n)) (hb : ∀ n, unit.mass (x n) = 0)
    (he : ∀ n, 0 ≤ excess (x n)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in tailFilter, ∀ M : ℕ, 0 < M →
      Bins.Blocks (x n) M → ε ≤ excess (x n)*power M := by
  have hc := local_pos hk hy
  obtain ⟨ρ,hr,hr'⟩ := small_product (show 0 < localPrice k y/3 by positivity) flawCost
  obtain ⟨I,hl,hu,h⟩ := s ρ hr
  have hv := I.pos
  have hp : 0 < localPrice k y*I.len/3 := by positivity
  obtain ⟨H,hH,hH',hs⟩ := radius hp (endCost k d) hl hu
  obtain ⟨r,h0,h1⟩ := exists_between
    (lt_min hH.pos (show 0 < y*I.len/2048 by positivity))
  obtain ⟨hrh,hz⟩ := lt_min_iff.mp h1
  obtain ⟨ε,hε,hε'⟩ := small_product hp (firstCost k*r^(-3/4:ℝ))
  refine ⟨ε,hε,?_⟩
  filter_upwards [h H hH.pos hH'] with n hn
  intro M hM hB
  have ha := test_scaled hn (hm n) (hb n) (he n) hH hH' hk hy h0 hrh.le
    (by linarith only [hz]) hM hB
  apply le_of_mul_le_mul_left _ (mul_pos (first_pos hk) (Real.rpow_pos_of_pos h0 (-3/4)))
  linarith only [ha,hε',hs,mul_lt_mul_of_pos_right hr' hv]

theorem cluster_floor (s : Bins.End u x m E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in tailFilter, ∀ M : ℕ, 0 < M →
      Bins.Blocks (x n) M → ε ≤ excess (x n)*power M := by
  obtain ⟨_,_,_,hk,hy,hs⟩ := supply s
  exact hs.floor hk hy (fun n => (s.pair n).bounded) (fun n => (s.pair n).bal)
    (fun n => (s.pair n).cost.1)

end Impact.Rate

