import Impact.Phase.Isolated
/-! Essential limits of the mean rate and the mean root. These limits
give derivatives of both primitives at every interior time. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

def Close (f : ℝ → ℝ) (c y : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᵐ t : ℝ, t ∈ win c r → |f t-y| ≤ ε

variable {f g : ℝ → ℝ} {m : ℝ → Mix} {M c L y r d z : ℝ}

theorem Close.tends (h : Close f c y) : Tendsto f (𝓝 c ⊓ ae volume) (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hg⟩ := h _ (half_pos hε)
  have hv : ∀ᶠ t in 𝓝 c ⊓ ae volume, t ∈ win c r := (window hr c).filter_mono inf_le_left
  filter_upwards [hv,hg.filter_mono inf_le_right] with t ht hx
  rw [Real.dist_eq]
  exact (hx ht).trans_lt (half_lt_self hε)

theorem Close.derivative (h : Close f c y) (hf : Nice f) :
    HasDerivAt (stock f) y c :=
  intervalIntegral.integral_hasDerivAt_of_tendsto_ae_right (hf.ii 0 c)
    hf.meas.stronglyMeasurable.stronglyMeasurableAtFilter h.tends

theorem Close.of_version (hg : Continuous g) (hr : 0 < r)
    (he : ∀ᵐ t : ℝ, t ∈ win c r → g t = f t) : Close f c (g c) := by
  intro ε hε
  obtain ⟨d,hd,hs⟩ := near ((window hr c).and
    (Metric.tendsto_nhds.mp (hg.tendsto c) _ hε))
  refine ⟨d,hd,?_⟩
  filter_upwards [he] with t ht h
  obtain ⟨h1,h2⟩ := hs _ h
  rw [Real.dist_eq] at h2
  rw [←ht h1];exact h2.le

theorem Close.isolated (hm : Schedule M m) (hL : Clock.Proper m L) (hc : c ∈ Ioo (0:ℝ) 1)
    (hq : Clock.backward m c = 0) (hw : Wins (Clock.forward m L c) 0 z)
    (hg : Continuous g) :
    Close (fun t => moment g (m t)) c (g z) := by
  intro ε hε
  obtain ⟨d,hd,hs⟩ := near ((isOpen_Ioo.eventually_mem hc).and (near_winner hm hq hw hg hε))
  refine ⟨d,hd,?_⟩
  filter_upwards [(ae_restrict_iff' unit.meas).mp hL] with t ht he
  obtain ⟨hi,hb⟩ := hs t he
  simp only [Clock.forward,Clock.backward,Clock.clip_eq (Ioo_subset_Icc_self hi)] at hb
  exact moment_bound (ht ⟨hi.1,hi.2.le⟩) (hm.buy.cap _) (hm.sell.cap _) hb

theorem close (hm : Schedule M m) (hL : Clock.Proper m L) (hc : c ∈ Ioo (0:ℝ) 1) :
    ∃ x z, Close (X m) c x ∧ Close (Z m) c z := by
  by_cases hq : future (X m) c = 0
  · have hb : Clock.backward m c = 0 := by rw [Clock.backward,Clock.clip_eq (Ioo_subset_Icc_self hc),hq]
    obtain ⟨z,_,hw,_⟩ := Clock.global_min hm hL (Ioo_subset_Icc_self hc)
    rw [hb] at hw
    have hf : Continuous billRate := by unfold billRate;fun_prop
    refine ⟨billRate z,z,?_,?_⟩
    · simpa only [moment_X] using Close.isolated hm hL hc hb hw hf
    simpa only [moment_Z,id_eq] using Close.isolated hm hL hc hb hw continuous_id
  obtain ⟨p,a,b,r,s⟩ := chart hm hL hc hq
  exact ⟨_,_,Close.of_version s.cx s.radius (s.physical.mono fun _ h h' => (h h').1),
    Close.of_version s.cz s.radius (s.physical.mono fun _ h h' => (h h').2)⟩

theorem continuous_close (h : ∀ t ∈ Ioo (0:ℝ) 1, Close f t (g t)) :
    ContinuousOn g (Ioo (0:ℝ) 1) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hg⟩ := h t ht (ε/3) (by positivity)
  refine ⟨r,hr,fun u hu h' => ?_⟩
  have hi : u ∈ win t r := win_iff.mpr (by rwa [Real.dist_eq] at h')
  obtain ⟨d,hd,hk⟩ := h u hu (ε/3) (by positivity)
  obtain ⟨s,hs,hv⟩ := near ((isOpen_Ioo.eventually_mem hi).and (window hd u))
  obtain ⟨x,hx,h1,h2⟩ := win_point (hg.and hk) u hs
  have ha := h1 (hv x hx).1
  have hb := h2 (hv x hx).2
  rw [Real.dist_eq,abs_lt]
  rw [abs_le] at ha hb
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hε]

end Impact.Phase

