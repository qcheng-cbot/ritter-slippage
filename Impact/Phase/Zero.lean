import Impact.Phase.Tie
/-! At a nonzero global extremum of inventory the continuous
representative of the net rate must vanish. No pointwise claim is
made about a chosen version of the original measurable controls. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {f g p a b x : ℝ → ℝ} {c r D M L l d K R : ℝ} {m : ℝ → Mix}

theorem near {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 c, P t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ win c r, P t := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r,hr,fun t ht => hb (by rw [Metric.mem_ball,Real.dist_eq];exact win_iff.mp ht)⟩

theorem window (hr : 0 < r) (c : ℝ) : ∀ᶠ t in 𝓝 c, t ∈ win c r :=
  Ioo_mem_nhds (by linarith) (by linarith)

theorem continuous_le {z : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hc : c ∈ win z r)
    (hh : ∀ᵐ t : ℝ, t ∈ win z r → f t ≤ g t) : f c ≤ g c := by
  by_contra! he
  obtain ⟨u,hu,hs⟩ := near ((isOpen_Ioo.eventually_mem hc).and
    (hg.continuousAt.eventually_lt hf.continuousAt he))
  obtain ⟨t,ht,h⟩ := win_point hh c hu
  exact (hs t ht).2.not_ge (h (hs t ht).1)

theorem vanishes (hx : ¬OneWay x c) (hf : Continuous f) (hr : 0 < r)
    (hi : win c r ⊆ unit.dom) (he : ∀ᵐ t : ℝ, t ∈ win c r → f t = x t) :
    f c = 0 := by
  by_contra hn
  let u := |f c|/2
  have hu : 0 < u := half_pos (abs_pos.mpr hn)
  obtain ⟨s,hs,h⟩ := near ((window hr c).and
    ((hf.continuousAt (x:=c)).tendsto.eventually
      (Ioo_mem_nhds (show f c-u < f c by linarith) (show f c < f c+u by linarith))))
  apply hx
  refine ⟨s,u,hs,hu,fun t ht => hi (h t ht).1,?_⟩
  rcases lt_or_gt_of_ne hn with hl|hl
  · right
    filter_upwards [he] with t ht
    intro ht'
    rw [←ht (h _ ht').1]
    have hb := (h _ ht').2.2
    unfold u at *
    rw [abs_of_neg hl] at hb ⊢
    linarith only [hb]
  left
  filter_upwards [he] with t ht
  intro ht'
  rw [←ht (h _ ht').1]
  have hb := (h _ ht').2.1
  unfold u at *
  rw [abs_of_pos hl] at hb ⊢
  linarith only [hb]

def net (p a b : ℝ → ℝ) (t : ℝ) := blend (p t) (a t^2) (b t^2)
def rootMean (p a b : ℝ → ℝ) (t : ℝ) := blend (p t) (a t) (b t)

structure Chart (m : ℝ → Mix) (p a b : ℝ → ℝ) (L c r : ℝ) : Prop where
  radius : 0 < r
  inside : win c r ⊆ unit.dom
  fraction : ∃ E, Mild p E
  plus : ∃ l M K, Band a l M K
  minus : ∃ l M K, Band b l M K
  ok : ∀ᵐ t : ℝ, t ∈ win c r → p t = share m t ∧
    Active (m t) (a t) (b t) (past (Z m) t+L) (future (X m) t)

theorem chart (hm : Schedule M m) (hL : Clock.Proper m L)
    (hc : c ∈ Ioo (0:ℝ) 1) (hq : future (X m) c ≠ 0) :
    ∃ p a b r, Chart m p a b L c r := by
  obtain ⟨a,b,R,d,l,V,K,w⟩ := patch hm hL hc hq
  obtain ⟨p,E,r,hp,hr,hR,_,hv⟩ := w.represent
  have hs := w.slice hr hR
  refine ⟨p,a,b,r,hr,hs.sub,⟨E,hp⟩,⟨l,V,K,w.plus⟩,⟨l,V,K,w.minus⟩,?_⟩
  filter_upwards [hv,w.ok] with t ht he
  exact fun hw => ⟨ht hw,he (win_mono (by linarith) hw)⟩

namespace Chart
variable (s : Chart m p a b L c r)
include s

theorem cp : Continuous p := s.fraction.choose_spec.cont

theorem ca : Continuous a := by obtain ⟨_,_,_,h⟩ := s.plus;exact h.reg.cont
theorem cb : Continuous b := by obtain ⟨_,_,_,h⟩ := s.minus;exact h.reg.cont
theorem posa (t) : 0 < a t := by obtain ⟨_,_,_,h⟩ := s.plus;exact h.pos_at t
theorem posb (t) : 0 < b t := by obtain ⟨_,_,_,h⟩ := s.minus;exact h.pos_at t
theorem cx : Continuous (net p a b) := by
  have hp := s.cp;have ha := s.ca;have hb := s.cb
  unfold net blend;fun_prop
theorem cz : Continuous (rootMean p a b) := by
  have hp := s.cp;have ha := s.ca;have hb := s.cb
  unfold rootMean blend;fun_prop

theorem physical : ∀ᵐ t : ℝ, t ∈ win c r → net p a b t = X m t ∧ rootMean p a b t = Z m t := by
  filter_upwards [s.ok] with t ht
  intro he
  obtain ⟨hp,ha⟩ := ht he
  rw [net,rootMean,hp]
  exact ⟨ha.repr.2.symm,ha.repr.1.symm⟩

theorem turn (hx : ¬OneWay (X m) c) : net p a b c = 0 :=
  vanishes hx s.cx s.radius s.inside (s.physical.mono fun _ ht he => (ht he).1)

theorem interior (hx : ¬OneWay (X m) c) : 0 < p c ∧ 0 < 1-p c :=
  Phase.interior (s.posa c) (s.posb c) (s.turn hx)

end Chart
end Impact.Phase

