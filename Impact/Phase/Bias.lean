import Impact.Phase.Arc
/-! At a positive inventory peak the slow side is buying. The roles
exchange at a negative trough. A strict imbalance persists nearby. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {m : ℝ → Mix} {a b p : ℝ → ℝ} {c r R e L M u v t : ℝ}

def tilt (p a b : ℝ) := majority < p ∧ (7+4*Real.sqrt 3)*a^2 < b^2
def bias (m : ℝ → Mix) (p a b : ℝ → ℝ) (c t : ℝ) :=
  (Peak (X m) c → tilt (p t) (a t) (b t)) ∧
  (Peak (-(X m)) c → tilt (1-p t) (b t) (a t))

theorem speed (ha : 0 < u) (h : slope*u < v) : (7+4*Real.sqrt 3)*u^2 < v^2 := by
  have he := pow_lt_pow_left₀ h (show 0 ≤ slope*u by unfold slope;positivity)
    (show (2:ℕ) ≠ 0 by decide)
  rw [mul_pow,show slope^2=7+4*Real.sqrt 3 by
    unfold slope;linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]] at he
  exact he

theorem tilt.nearby (hp : Continuous p) (ha : Continuous a) (hb : Continuous b)
    (ht : tilt (p c) (a c) (b c)) :
    ∀ᶠ t in 𝓝 c, tilt (p t) (a t) (b t) :=
  (continuousAt_const.eventually_lt hp.continuousAt ht.1).and
    ((continuousAt_const.mul (ha.continuousAt.pow 2)).eventually_lt
      (hb.continuousAt.pow 2) ht.2)

theorem Chart.bias (s : Chart m p a b L c R) (hm : Schedule M m) (ht : Turn (X m) c)
    (h : Arc m p a b L c r e) : Phase.bias m p a b c c := by
  have hx : Nice (X m) := ⟨_,hm.x⟩
  have hw := h.twin c (center h.rad _)
  have he := s.turn (ht.critical hx hm.balanced).2
  constructor
  · intro hp
    have hq := (stock_future hx hm.balanced (Ioo_subset_Icc_self ht.1) hp.2).trans_lt
      (neg_neg_of_pos hp.1)
    have hr := hw.ratio hq
    exact ⟨tilted hw.apos hw.bpos hr he,speed hw.apos hr⟩
  intro hp
  have hq := (stock_future hx.neg (mass_neg _ hm.balanced) (Ioo_subset_Icc_self ht.1)
    hp.2).trans_lt (neg_neg_of_pos hp.1)
  rw [future_neg] at hq
  have hr := hw.symm.ratio hq
  have he' : blend (1-p c) (b c^2) (a c^2) = 0 := by
    unfold net blend at he
    unfold blend
    linarith only [he]
  exact ⟨tilted hw.bpos hw.apos hr he',speed hw.bpos hr⟩

theorem Chart.nearby (s : Chart m p a b L c R) (hc : Phase.bias m p a b c c) :
    ∀ᶠ t in 𝓝 c, Phase.bias m p a b c t := by
  have hi : ∀ᶠ t in 𝓝 c, Peak (X m) c → tilt (p t) (a t) (b t) := by
    by_cases hp : Peak (X m) c
    · exact (tilt.nearby s.cp s.ca s.cb (hc.1 hp)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ hh => False.elim (hp hh)
  have hj : ∀ᶠ t in 𝓝 c, Peak (-(X m)) c → tilt (1-p t) (b t) (a t) := by
    by_cases hp : Peak (-(X m)) c
    · exact (tilt.nearby (continuous_const.sub s.cp) s.cb s.ca (hc.2 hp)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ hh => False.elim (hp hh)
  exact hi.and hj

theorem Chart.focus (s : Chart m p a b L c R) (hm : Schedule M m) (ht : Turn (X m) c) :
    ∃ r e, Arc m p a b L c r e ∧ ∀ t ∈ win c r, Phase.bias m p a b c t := by
  obtain ⟨d,e,h⟩ := s.arc hm (ht.critical ⟨_,hm.x⟩ hm.balanced).2
  obtain ⟨r,hr,hi⟩ := near ((window h.rad c).and (s.nearby (s.bias hm ht h)))
  exact ⟨r,e,⟨hr,h.floor,fun t h' => h.inside (hi t h').1,
    fun t h' => h.twin t (hi t h').1,fun t h' => h.used t (hi t h').1,
    h.realize.mono fun t h0 h' => h0 (hi t h').1⟩,fun t h' => (hi t h').2⟩

end Impact.Phase

