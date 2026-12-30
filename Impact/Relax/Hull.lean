import Impact.Price
/-! A closed system of linear moment inequalities on a cell of length D.
It is valid for any time sharing, and sufficient for compression to two
nonzero rates with no increase of quadratic expenditure. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax


def spent (a q p : ℝ) := 2*a*q - a^2*p
def quartic (z q p : ℝ) := 3*z^2*p - 2*z^3*q

structure Hull (M q p e : ℝ) : Prop where
  qn : 0 ≤ q
  pn : 0 ≤ p
  en : 0 ≤ e
  limit : p ≤ M*q
  lower : ∀ z : ℝ, quartic |z| q p ≤ e

structure Both (M D q p e r b g : ℝ) : Prop where
  pos : 0 < D
  buy : Hull M q p e
  sell : Hull M r b g
  space : ∀ a f, spent a q p + spent f r b ≤ D

theorem quartic_le {x : ℝ} (hx : 0 ≤ x) (z : ℝ) :
    quartic |z| x (x^2) ≤ x^4 := by
  have he := mul_nonneg (mul_nonneg hx (sq_nonneg (x-|z|)))
    (add_nonneg hx (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg z)))
  unfold quartic
  linarith only [he]

variable {M D q p e r b g : ℝ}

namespace Hull

def side (h : Hull M q p e) (hd : 0 < D) : Side :=
  ⟨q^2/p/D,p/q,div_nonneg (div_nonneg (sq_nonneg _) h.pn) hd.le,div_nonneg h.pn h.qn⟩

theorem bounded (h : Hull M q p e) (hd : 0 < D) (hm : 0 ≤ M) : (h.side hd).z ≤ M := by
  change p/q ≤ M
  rcases h.qn.eq_or_lt with eq|eq
  · rw [←eq,div_zero];exact hm
  exact (div_le_iff₀ eq).mpr h.limit

theorem need (h : Hull M q p e) (hd : 0 < D) :
    D*(h.side hd).d = spent (q/p) q p := by
  change D*(q^2/p/D) = 2*(q/p)*q - (q/p)^2*p
  rw [mul_div_cancel₀ _ hd.ne']
  by_cases hz : p = 0
  · simp [hz]
  field_simp
  ring

theorem moments (h : Hull M q p e) (hd : 0 < D) (hs : ∀ a, spent a q p ≤ D) :
    D*(h.side hd).q = q ∧ D*(h.side hd).p = p ∧ D*(h.side hd).e ≤ e := by
  by_cases hp : p = 0
  · have hq : q = 0 := by
      by_contra hn
      have he := hs ((D+1)/q)
      rw [spent,hp,mul_zero,sub_zero,mul_assoc,div_mul_cancel₀ _ hn] at he
      linarith
    simp only [side,Side.q,Side.p,Side.e,hp,hq]
    simpa using h.en
  have hq : q ≠ 0 := by
    intro hn
    have he := h.limit
    rw [hn,mul_zero] at he
    exact hp (he.antisymm h.pn)
  refine ⟨?_,?_,?_⟩
  · change D*(q^2/p/D * (p/q)) = q
    field_simp
  · change D*(q^2/p/D * (p/q)^2) = p
    field_simp
  · refine le_trans (le_of_eq ?_) (h.lower (p/q))
    rw [abs_of_nonneg (div_nonneg h.pn h.qn)]
    change D*(q^2/p/D * (p/q)^4) = 3*(p/q)^2*p-2*(p/q)^3*q
    field_simp
    ring

end Hull

namespace Both
variable (h : Both M D q p e r b g)

def mix (h : Both M D q p e r b g) : Mix :=
  ⟨h.buy.side h.pos,h.sell.side h.pos,by
    apply le_of_mul_le_mul_left _ h.pos
    rw [mul_add,h.buy.need,h.sell.need,mul_one]
    exact h.space _ _⟩

theorem match_all (h : Both M D q p e r b g) :
    D*h.mix.x = p-b ∧ D*h.mix.z = q-r ∧ D*h.mix.a ≤ e+g ∧ D*h.mix.b = p+b := by
  obtain ⟨hq,hp,he⟩ := h.buy.moments h.pos (fun a => by simpa [spent] using h.space a 0)
  obtain ⟨hr,hb,hg⟩ := h.sell.moments h.pos (fun a => by simpa [spent] using h.space 0 a)
  simp only [mix,Mix.x,Mix.z,Mix.a,Mix.b,mul_sub,mul_add,hq,hp,hr,hb,true_and,and_true]
  exact add_le_add he hg

end Both

theorem side_spent (w : Side) (a : ℝ) : spent a w.q w.p ≤ w.d := by
  unfold spent Side.p Side.q
  linarith only [mul_nonneg w.dn (sq_nonneg (1-a*w.z))]

theorem side_hull {w : Side} (hw : w.z ≤ M) : Hull M w.q w.p w.e := by
  refine ⟨w.qn,w.pn,w.en,?_,?_⟩
  · unfold Side.p Side.q
    linarith only [mul_le_mul_of_nonneg_right hw w.qn,show w.q = w.d*w.z from rfl,
      mul_le_mul_of_nonneg_right hw (mul_nonneg w.dn w.zn)]
  intro z
  have he := mul_le_mul_of_nonneg_left (quartic_le w.zn z) w.dn
  unfold quartic at he
  unfold quartic Side.e Side.q Side.p
  linarith only [he]

end Impact.Relax
