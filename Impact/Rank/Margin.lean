import Impact.Rank.Plates

/-! Matching a rectangular disk cover to the two unbounded ranges of the
supporting-line parameter. -/
namespace Impact.Rank

def Exterior (x y : ℝ) : Prop :=
  scale^2*(x^2+y^2) ≤ 11520000 ∨ 101000000*10000000^2 ≤ scale^2*(x^2+y^2)

def Dir.band (d : Dir) : Bool := decide (72000000 ≤ d.c) && decide (d.c ≤ 101000000)

theorem Dir.exterior {d : Dir} {x y e : ℝ}
    (hs : d.band = true) (ht : Outside d.rate |d.proj x y| e)
    (hg : Exterior x y) (hc : e < x^2+y^2) : d.gives x y ((x^2+y^2+e)/2) := by
  simp only [band,Bool.and_eq_true,decide_eq_true_eq] at hs
  have hs₀ : 0 < (scale:ℝ) := by norm_num [scale]
  have hv : 0 ≤ e := by simpa using ht 0 le_rfl (.inl (by norm_num))
  have hc₀ : (72000000:ℝ) ≤ d.c := by exact_mod_cast hs.1
  have hc₁ : (d.c:ℝ) ≤ 101000000 := by exact_mod_cast hs.2
  have hc₂ : 0 < (d.c:ℝ) := lt_of_lt_of_le (by norm_num) hc₀
  have hd : 0 < d.rate := div_pos hc₂ (sq_pos_of_pos hs₀)
  let n := x^2+y^2
  let m := Real.sqrt (n/d.rate)
  have hn : 0 < n := hv.trans_lt hc
  have hm : 0 < m := Real.sqrt_pos.mpr (div_pos hn hd)
  have hq : d.rate*m^2 = n := by
    unfold m
    rw [Real.sq_sqrt (div_pos hn hd).le,mul_div_cancel₀ _ hd.ne']
  have hq' : d.c*m^2 = scale^2*n := by
    unfold rate at hq
    field_simp at hq
    linarith only [hq]
  have hm₁ : m ≤ 2/5 ∨ 10000000 ≤ m := by
    rcases hg with hl|hr
    · left
      have ha : d.c*m^2 ≤ (d.c:ℝ)*(2/5)^2 := by
        rw [hq']
        linarith only [hl,hc₀]
      exact le_of_sq_le_sq (le_of_mul_le_mul_left ha hc₂) (by norm_num)
    · right
      have ha : d.c*(10000000:ℝ)^2 ≤ d.c*m^2 := by
        rw [hq']
        exact (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)).trans hr
      exact le_of_sq_le_sq (le_of_mul_le_mul_left ha hc₂) hm.le
  have hu := ht m hm.le hm₁
  have ha : |d.proj x y| ≤ d.rate*m := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [show e < n from hc,hu,hq]
  rw [hq] at hu
  have hb : |d.proj x y|^2 ≤ d.rate*((n+e)/2) := by
    linarith only [mul_le_mul_of_nonneg_left ha (abs_nonneg (d.proj x y)),
      mul_le_mul_of_nonneg_left hu hd.le,hq]
  rw [sq_abs] at hb
  unfold proj rate at hb
  rw [div_pow] at hb
  field_simp at hb
  change _ ≤ (d.c:ℝ)*((n+e)/2)
  linarith only [hb]

def Plan.whole (L : List Plane) (a : Plan) :=
  check L a (-101000000000) 101000000000 0 101000000000

theorem Plan.complete {L : List Plane} {a : Plan} {x y e : ℝ} (hc : whole L a = true)
    (hp : ∀ d ∈ L, Plane.paid d (scale*x) (scale*y) (scale^2*e))
    (ht : Exterior x y → e < x^2+y^2 → x^2+y^2 ≤ (x^2+y^2+e)/2) :
    x^2+y^2 ≤ e := by
  by_contra! he
  have hn : ¬Exterior x y := fun h => by linarith only [ht h he,he]
  unfold Exterior at hn
  push Not at hn
  let X : ℝ := scale*x
  let Y : ℝ := scale*y
  let E : ℝ := scale^2*e
  have r : X^2+Y^2 = scale^2*(x^2+y^2) := by unfold X Y; ring
  have s : (11520000:ℝ) < X^2+Y^2 := r.symm ▸ hn.1
  have t : X^2+Y^2 < 101000000*10000000^2 := r.symm ▸ hn.2
  have bx : -101000000000 ≤ X ∧ X ≤ 101000000000 := by
    constructor <;> nlinarith only [t,sq_nonneg Y]
  have by' : -101000000000 ≤ Y ∧ Y ≤ 101000000000 := by
    constructor <;> nlinarith only [t,sq_nonneg X]
  have pr : X^2+Y^2 ≤ E := by
    rcases le_total 0 Y with h|h
    · have hz : Central X Y E := fun v => (s.not_ge v).elim
      exact sound hp hz a hc (by norm_num; exact bx.1) (by norm_num; exact bx.2)
        (by norm_num; exact h) (by norm_num; exact by'.2)
    · have hz : Central (-X) (-Y) E := by
        intro v
        rw [neg_sq,neg_sq] at v
        exact (s.not_ge v).elim
      have hp' : ∀ d ∈ L, Plane.paid d (-X) (-Y) E := fun d hd => Plane.reverse (hp d hd)
      have v := sound hp' hz a hc (by norm_num; linarith [bx.2]) (by norm_num; linarith [bx.1])
        (by norm_num; linarith) (by norm_num; linarith [by'.1])
      simpa using v
  rw [r] at pr
  exact he.not_ge (le_of_mul_le_mul_left pr (by norm_num [scale]))

end Impact.Rank
