import Impact.Whole.Ties
/-! The speed bound for the day permits a stronger conclusion at each
nonzero global inventory extremum and on a neighborhood of it. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Choice Strict Relax Phase Moving

variable {m : ℝ → Mix} {M c : ℝ} {a b p : ℝ → ℝ}

def localBias (f : ℝ → ℝ) (c p a b : ℝ) :=
  Peak f c → 16/17 < p ∧ 16*a^2 < b^2

theorem extend_bias {f : ℝ → ℝ} (hp : Continuous p) (ha : Continuous a) (hb : Continuous b)
    (ht : tilt (p c) (a c) (b c) ∨ ¬Peak f c)
    (hr : 16*a c^2 < b c^2 ∨ 16*b c^2 < a c^2)
    (hz : p c*a c^2 = (1-p c)*b c^2) :
    ∀ᶠ t in 𝓝 c, localBias f c (p t) (a t) (b t) := by
  rcases ht with ht|he
  · have hu : 16*a c^2 < b c^2 := hr.resolve_right (by
      have hh := ht.2
      intro h
      linarith only [h,hh,sq_nonneg (b c),sq_nonneg (a c),
        mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg (a c))])
    have hs := share hu hz
    have hg := (continuousAt_const.eventually_lt hp.continuousAt hs).and
      ((continuousAt_const.mul (ha.continuousAt.pow 2)).eventually_lt
        (hb.continuousAt.pow 2) hu)
    exact hg.mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => False.elim (he h)

theorem strong (hm : Schedule M m) (hb : 0 < B m) (hz : I m+threshold*(A m+B m)=0)
    (ht : Turn (X m) c) :
    ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ win c r ⊆ unit.dom ∧
      ∀ᵐ t : ℝ, t ∈ win c r →
        (m t).buy.d+(m t).sell.d = 1 ∧ e < (m t).buy.d ∧ e < (m t).sell.d ∧
        0 < (m t).buy.z ∧ 0 < (m t).sell.z ∧
        localBias (X m) c (m t).buy.d (m t).buy.z (m t).sell.z ∧
        localBias (-(X m)) c (m t).sell.d (m t).sell.z (m t).buy.z := by
  obtain ⟨p,a,b,L,r,e,hp,ha,hb',_,h,hc,he⟩ := centered hm hz ht
  have hi := center h.rad c
  have hv := dichotomy (h.twin _ hi) (optimal_q hm hb hz (h.inside hi))
  have hj := he c hi
  have hx : p c*a c^2=(1-p c)*b c^2 := sub_eq_zero.mp hc
  have hx' : (1-p c)*b c^2 = (1-(1-p c))*a c^2 := by rw [sub_sub_cancel,hx]
  have h1 := extend_bias (f:=X m) hp ha hb'
    (or_iff_not_imp_right.mpr (fun h => hj.1 (not_not.mp h))) hv hx
  have h2 := extend_bias (f:=-(X m)) (p:=fun t => 1-p t) (continuous_const.sub hp) hb' ha
    (or_iff_not_imp_right.mpr (fun h => hj.2 (not_not.mp h))) hv.symm hx'
  obtain ⟨d,hd,hi'⟩ := near ((window h.rad c).and (h1.and h2))
  refine ⟨d,e,hd,h.floor,fun _ hw => h.inside (hi' _ hw).1,?_⟩
  filter_upwards [h.realize] with t hw hk
  obtain ⟨hh,hj'⟩ := hi' t hk
  obtain ⟨h0,h3,h4,h5⟩ := hw hh
  have hf := h.twin t hh
  rw [h0,h3,h4,h5]
  exact ⟨by ring,(h.used _ hh).1,(h.used _ hh).2,hf.apos,hf.bpos,hj'⟩

end Impact.Whole

