import Impact.Rate.Chord
/-! Pass the two moment tests to an almost extremizing sequence. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {x u : ℕ → ℝ → ℝ} {m : ℝ → Mix} {E : ℝ → ℝ}
    {I : Cell} {a b W ρ y : ℝ}

theorem enough_abs (s : Bins.End u x m E) (hi : I.dom ⊆ unit.dom) (hy : 0 < y)
    (hv : ∀ᵐ t : ℝ, t ∈ I.dom → 2*y ≤ volumeRate m t) :
    ∀ᶠ n in tailFilter, y*I.len ≤ I.mass (mag (x n)) := by
  have hn := s.cl.size
  have hh : I.mass (fun _ => 2*y) ≤ I.mass (volumeRate m) := by
    have hj : IntegrableOn (volumeRate m) unit.dom := hn.ig
    apply integral_mono_ae (I.intg continuous_const) (hj.mono_set hi)
    filter_upwards [ae_restrict_of_ae hv,ae_restrict_mem I.meas] with t he ht
    exact he ht
  rw [Cell.mass_const] at hh
  have hd : y*I.len < I.mass (volumeRate m) := by linarith only [hh,mul_pos hy I.pos]
  exact ((hn.mass hi).eventually (lt_mem_nhds hd)).mono fun _ h => le_of_lt h

def slack (m : ℝ → Mix) (a b W t : ℝ) := (-W)*Bins.test a b 0 (m t).buy (m t).sell

theorem residual_moment (s : Bins.End u x m E) (hi : I.dom ⊆ unit.dom) (hr : 0 < ρ)
    (hv : ∀ᵐ t : ℝ, t ∈ I.dom → slack m a b W t ≤ ρ/2)
    (hc : ∀ q : ℝ, |q| ≤ 512 →
      (root q-offset0 a (slope a b)-slope a b*q)^2 ≤ W * (-Bins.read a b 0 q)) :
    ∀ᶠ n in tailFilter, I.mass (fun t => residue (offset0 a (slope a b)) (slope a b)
      (x n) t ^ 2) ≤ ρ*I.len := by
  have hn : Trace (fun n t => (-W)*Bins.read a b 0 (x n t)) (slack m a b W) :=
    (s.buy a b 0).scale (-W)
  have hh : I.mass (slack m a b W) ≤ I.mass (fun _ => ρ/2) := by
    have hj : IntegrableOn (slack m a b W) unit.dom := hn.ig
    apply integral_mono_ae (hj.mono_set hi) (I.intg continuous_const)
    filter_upwards [ae_restrict_of_ae hv,ae_restrict_mem I.meas] with t he ht
    exact he ht
  rw [Cell.mass_const] at hh
  have hd : I.mass (slack m a b W) < ρ*I.len := by linarith only [hh,mul_pos hr I.pos]
  filter_upwards [(hn.mass hi).eventually (gt_mem_nhds hd)] with n h
  refine le_trans ?_ (le_of_lt h)
  have hh := (s.pair n).bounded
  have hm := (residue_nice hh (offset0 a (slope a b)) (slope a b)).2.power 2
  have hl : IntegrableOn (fun t => (-W)*Bins.read a b 0 (x n t)) unit.dom := hn.terms _
  apply integral_mono (hm.choose_spec.ig.mono_set hi) (hl.mono_set hi)
  intro t
  simpa only [residue,offset,drive,neg_mul,mul_neg] using hc _ (hh.bound t)

end Impact.Rate

