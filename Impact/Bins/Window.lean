import Impact.Bins.Profile
/-! A uniform strict margin is available throughout a window. We use
the continuous representatives only for the limiting tests. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate
open Phase Moving

def pred (a b e p x y : ℝ) :=
  spent (1/a) (p*x) (p*x^2) + (1-toll e)*spent (1/b) ((1-p)*y) ((1-p)*y^2) - (1-toll e)

variable {u x : ℕ → ℝ → ℝ} {m : ℝ → Mix} {E p a b f : ℝ → ℝ}
    {L c r d e ε : ℝ}

theorem pred_self {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (e p : ℝ) :
    pred A B e p A B = toll e*p := by
  unfold pred spent
  field_simp
  ring

theorem pred_near (hp : Continuous p) (ha : Continuous a) (hb : Continuous b)
    (h0 : 0 < a c) (h1 : 0 < b c) (he : 0 < e) :
    ∀ᶠ t in 𝓝 c, toll e*(p c-e/2) < pred (a c) (b c) e (p t) (a t) (b t) := by
  have hc : Continuous (fun t => pred (a c) (b c) e (p t) (a t) (b t)) := by
    unfold pred spent
    fun_prop
  apply continuousAt_const.eventually_lt hc.continuousAt
  rw [pred_self h0 h1]
  exact mul_lt_mul_of_pos_left (sub_lt_self _ (half_pos he)) (toll_pos he)

theorem Matches.eq {t : ℝ} (h : Phase.Matches m p a b t) (A B e : ℝ) :
    test A B e (m t).buy (m t).sell = pred A B e (p t) (a t) (b t) ∧
    test B A e (m t).sell (m t).buy = pred B A e (1-p t) (b t) (a t) := by
  unfold test pred Side.q Side.p
  simp only [h.1,h.2.1,h.2.2.1,h.2.2.2,sub_sub_cancel,and_self]

theorem margin {C : Cell} {P : ℝ} (he : 0 < e) (hc : C.dom ⊆ unit.dom)
    (hi : Integrable f μ) (hf : ∀ᵐ t : ℝ, t ∈ C.dom → toll e*(P-e/2) < f t) :
    toll e*(C.len*(P-e)) < C.mass f := by
  have hi' : IntegrableOn f unit.dom := hi
  have hh : C.mass (fun _ => toll e*(P-e/2)) ≤ C.mass f := by
    apply integral_mono_ae (C.intg continuous_const) (hi'.mono_set hc)
    filter_upwards [ae_restrict_of_ae hf,ae_restrict_mem C.meas] with t hx ht
    exact (hx ht).le
  rw [Cell.mass_const] at hh
  refine lt_of_lt_of_le ?_ hh
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (by linarith only [he])
    (toll_pos he)) C.pos

theorem End.window (hs : End u x m E)
    (hp : Continuous p) (ha : Continuous a) (hb : Continuous b)
    (g : Arc m p a b L c r d) (he : 0 < e) (he' : e < 1) :
    ∃ R, 0 < R ∧ win c R ⊆ unit.dom ∧ ∀ C : Cell, C.dom ⊆ win c R →
      ∀ᶠ n in tailFilter, C.len*(p c-e) < time C (u n) (a c^2) e ∧
        C.len*(1-p c-e) < time C (-(u n)) (b c^2) e := by
  have h := g.twin c (center g.rad c)
  have h1 := pred_near hp ha hb h.apos h.bpos he
  have h2 := pred_near (p:=fun t => 1-p t) (continuous_const.sub hp) hb ha h.bpos h.apos he
  obtain ⟨R,hR,hc⟩ := near ((Phase.window g.rad c).and (h1.and h2))
  have hu : win c R ⊆ unit.dom := fun _ ht => g.inside (hc _ ht).1
  refine ⟨R,hR,hu,fun C hC => hs.times (hC.trans hu) h.apos h.bpos he he'.le ?_ ?_⟩
  · apply margin he (hC.trans hu) (hs.buy _ _ _).ig
    filter_upwards [g.realize] with t ht
    intro hw
    have hk := hc t (hC hw)
    rw [(Matches.eq (ht hk.1) _ _ _).1]
    exact hk.2.1
  apply margin he (hC.trans hu) (hs.sell _ _ _).ig
  filter_upwards [g.realize] with t ht
  intro hw
  have hk := hc t (hC hw)
  rw [(Matches.eq (ht hk.1) _ _ _).2]
  exact hk.2.2

end Impact.Bins

