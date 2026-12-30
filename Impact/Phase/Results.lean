import Impact.Phase.Interior
/-! Consequences for every positive-volume relaxed optimum. The identities
at the extremum are for continuous representatives. The inequalities
over a neighborhood hold for the original controls almost everywhere. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {m : ℝ → Mix} {M c r : ℝ}

def Asymmetric (m : ℝ → Mix) (c t : ℝ) :=
  (Peak (X m) c → tilt (m t).buy.d (m t).buy.z (m t).sell.z) ∧
  (Peak (-(X m)) c → tilt (m t).sell.d (m t).sell.z (m t).buy.z)

theorem centered (hm : Schedule M m) (hz : I m + threshold*(A m+B m) = 0)
    (ht : Turn (X m) c) :
    ∃ p a b L r e, Continuous p ∧ Continuous a ∧ Continuous b ∧
       (∃ E, Mild p E) ∧ Arc m p a b L c r e ∧ net p a b c = 0 ∧
       (∀ t ∈ win c r, bias m p a b c t) := by
  obtain ⟨hq,hx⟩ := ht.critical ⟨_,hm.x⟩ hm.balanced
  obtain ⟨L,hL⟩ := support hm hz
  obtain ⟨p,a,b,R,s⟩ := chart hm hL ht.1 hq
  obtain ⟨r,e,h,he⟩ := s.focus hm ht
  exact ⟨p,a,b,L,r,e,s.cp,s.ca,s.cb,s.fraction,h,s.turn hx,he⟩

theorem dominance (hm : Schedule M m) (hz : I m + threshold*(A m+B m) = 0)
    (ht : Turn (X m) c) :
    ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ win c r ⊆ unit.dom ∧
      ∀ᵐ t : ℝ, t ∈ win c r →
        (m t).buy.d + (m t).sell.d = 1 ∧ e < (m t).buy.d ∧ e < (m t).sell.d ∧
        0 < (m t).buy.z ∧ 0 < (m t).sell.z ∧ Asymmetric m c t := by
  obtain ⟨p,a,b,L,r,e,_,_,_,_,h,_,he⟩ := centered hm hz ht
  refine ⟨r,e,h.rad,h.floor,h.inside,?_⟩
  filter_upwards [h.realize] with t hw hi
  obtain ⟨hp,hs,ha,hb⟩ := hw hi
  have hv := h.twin t hi
  rw [Asymmetric,hp,hs,ha,hb]
  exact ⟨by ring,(h.used _ hi).1,(h.used _ hi).2,hv.apos,hv.bpos,he _ hi⟩

theorem algebra (hm : Schedule M m) (hz : I m + threshold*(A m+B m) = 0)
    (ht : Turn (X m) c) :
    ∃ p a b : ℝ, 0 < p ∧ p < 1 ∧ 0 < a ∧ 0 < b ∧ p*a^2 = (1-p)*b^2 ∧
      future (X m) c = 2*threshold*(a-b)*(a^2+b^2) ∧
      (a^2+b^2-4*a*b)*(a^2+b^2) = 2*a*b ∧
      (Peak (X m) c → tilt p a b) ∧ (Peak (-(X m)) c → tilt (1-p) b a) := by
  obtain ⟨p,a,b,L,r,e,_,_,_,_,h,hc,he⟩ := centered hm hz ht
  have hi := center h.rad c
  have hv := h.twin c hi
  obtain ⟨hu,hw⟩ := h.used c hi
  exact ⟨p c,a c,b c,h.floor.trans hu,by linarith only [h.floor,hw],hv.apos,hv.bpos,
    sub_eq_zero.mp hc,hv.price,hv.relation,he _ hi⟩

end Impact.Phase

