import Impact.Phase.Zero
/-! Simultaneous activity holds throughout an open window up to null
sets. On that window both extended levels minimize the price everywhere. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {f a b p : ℝ → ℝ} {m : ℝ → Mix} {M c r L y q a' b' u v : ℝ} {w : Mix}

def Matches (m : ℝ → Mix) (p a b : ℝ → ℝ) (t : ℝ) :=
  (m t).buy.d = p t ∧ (m t).sell.d = 1-p t ∧ (m t).buy.z = a t ∧ (m t).sell.z = b t

theorem dual_action (h : Active w a' b' y q) (hb : 0 < w.buy.d) (hs : 0 < w.sell.d) :
    w.buy.z = a' ∧ w.sell.z = b' ∧ Wins y q a' ∧ Wins y q (-b') :=
  ⟨(h.buy hb).1,(h.sell hs).1,(h.buy hb).2,(h.sell hs).2⟩

theorem full_min (hm : Schedule M m) (hf : Continuous f) (hi : win c r ⊆ unit.dom)
    (he : ∀ᵐ t : ℝ, t ∈ win c r → Wins (past (Z m) t+L) (future (X m) t) (f t))
    (ht : u ∈ win c r) : Wins (past (Z m) u+L) (future (X m) u) (f u) := by
  have hy := Clock.cf hm L
  have hq := Clock.cb hm
  intro z
  have hh : Continuous (fun t => Clock.localH m L t (f t)) := by unfold Clock.localH H;fun_prop
  have hk : Continuous (fun t => Clock.localH m L t z) := by unfold Clock.localH H;fun_prop
  have ho : ∀ᵐ t : ℝ, t ∈ win c r → Clock.localH m L t (f t) ≤ Clock.localH m L t z := by
    filter_upwards [he] with t hx
    intro hw
    simp only [Clock.localH,Clock.forward,Clock.backward,Clock.clip_eq (unit.sub (hi hw))]
    exact hx hw z
  have ha := continuous_le hh hk ht ho
  simpa only [Clock.localH,Clock.forward,Clock.backward,Clock.clip_eq (unit.sub (hi ht))] using ha

structure Arc (m : ℝ → Mix) (p a b : ℝ → ℝ) (L c r e : ℝ) : Prop where
  rad : 0 < r
  floor : 0 < e
  inside : win c r ⊆ unit.dom
  twin : ∀ t ∈ win c r, Tie (past (Z m) t+L) (future (X m) t) (a t) (b t)
  used : ∀ t ∈ win c r, e < p t ∧ e < 1-p t
  realize : ∀ᵐ t : ℝ, t ∈ win c r → Matches m p a b t

theorem Chart.arc (s : Chart m p a b L c r) (hm : Schedule M m)
    (hx : ¬OneWay (X m) c) :
    ∃ w e, Arc m p a b L c w e := by
  obtain ⟨h1,h2⟩ := s.interior hx
  let e := min (p c) (1-p c)/2
  have he : 0 < e := half_pos (lt_min h1 h2)
  have hb : e < p c := by unfold e;linarith [min_le_left (p c) (1-p c)]
  have hs : e < 1-p c := by unfold e;linarith [min_le_right (p c) (1-p c)]
  have hp := s.cp
  have hg : ∀ᶠ t in 𝓝 c, e < p t := continuousAt_const.eventually_lt hp.continuousAt hb
  have hd : ∀ᶠ t in 𝓝 c, e < 1-p t :=
    continuousAt_const.eventually_lt (continuousAt_const.sub hp.continuousAt) hs
  obtain ⟨w,hw,hv⟩ := near ((window s.radius c).and (hg.and hd))
  have hi : win c w ⊆ unit.dom := fun t ht => s.inside (hv t ht).1
  have ht : ∀ᵐ t : ℝ, t ∈ win c w → Matches m p a b t ∧
      Wins (past (Z m) t+L) (future (X m) t) (a t) ∧
      Wins (past (Z m) t+L) (future (X m) t) (-b t) := by
    filter_upwards [s.ok] with t h
    intro h'
    obtain ⟨h0,hu,hv'⟩ := hv t h'
    obtain ⟨h3,h4⟩ := h h0
    change p t = (m t).buy.d at h3
    have h5 : (m t).sell.d = 1-p t := by linarith only [h3,h4.full]
    obtain ⟨h6,h7,h8⟩ := dual_action h4 (h3 ▸ he.trans hu) (by rw [h5];exact he.trans hv')
    exact ⟨⟨h3.symm,h5,h6,h7⟩,h8⟩
  refine ⟨w,e,hw,he,hi,?_,fun t h => (hv t h).2,ht.mono fun _ h h' => (h h').1⟩
  intro t h
  exact ⟨s.posa t,s.posb t,full_min hm s.ca hi (ht.mono fun _ k hu => (k hu).2.1) h,
    full_min hm s.cb.neg hi (ht.mono fun _ k hu => (k hu).2.2) h⟩

theorem center (hr : 0 < r) (c : ℝ) : c ∈ win c r := ⟨by linarith,by linarith⟩

end Impact.Phase

