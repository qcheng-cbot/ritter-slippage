import Impact.Rank.Rays

/-! Finite covers by sublevel sets of a quadratic minus an affine function.
Each bisection may use any integer cut, so the rectangles can be refined
where a small amount of slack is available. -/

namespace Impact.Rank

structure Plane where
  a : ℤ
  b : ℤ
  c : ℕ

def Plane.ofSpan (d : Dir) (l h : ℕ) : Plane :=
  ⟨((l:ℤ)+h)*d.a, ((l:ℤ)+h)*d.b, d.c*l*h⟩

def Plane.paid (d : Plane) (x y e : ℝ) : Prop :=
  |(d.a:ℝ)*x+(d.b:ℝ)*y| ≤ e+d.c

theorem Plane.fromSpan (d : Dir) {x y e : ℝ} {l h : ℕ}
    (hpay : Span d.rate |d.proj x y| e l h) :
    (ofSpan d l h).paid (scale*x) (scale*y) (scale^2*e) := by
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  unfold Span Dir.rate Dir.proj Dir.dot at hpay
  rw [abs_div,abs_of_pos hs] at hpay
  unfold paid ofSpan
  push_cast
  have he : ((l:ℝ)+h)*d.a*(scale*x)+((l:ℝ)+h)*d.b*(scale*y) =
      ((l:ℝ)+h)*scale*((d.a:ℝ)*x+(d.b:ℝ)*y) := by ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((l:ℝ)+h)*scale)]
  field_simp at hpay
  linarith only [hpay]

theorem Plane.reverse {x y e : ℝ} {d : Plane} (h : d.paid x y e) : d.paid (-x) (-y) e := by
  unfold paid at *
  rwa [mul_neg,mul_neg,← neg_add,abs_neg]

def Plane.corner (d : Plane) (neg : Bool) (x y : ℤ) :=
  let s := if neg then (-1:ℤ) else 1
  decide (x^2+y^2+(d.c:ℤ) ≤ s*(d.a*x+d.b*y))

def Plane.rectangle (d : Plane) (neg : Bool) (l r b t : ℤ) :=
  d.corner neg l b && d.corner neg r b &&
  d.corner neg l t && d.corner neg r t

private theorem chord {l r x a c : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (pl : l^2+c ≤ a*l) (pr : r^2+c ≤ a*r) : x^2+c ≤ a*x := by
  rcases (hl.trans hr).eq_or_lt with h|h
  · rwa [← show l = x from hl.antisymm (hr.trans h.ge)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [mul_le_mul_of_nonneg_left pl (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left pr (sub_nonneg.mpr hl),
    mul_nonneg (sub_nonneg.mpr (hl.trans hr))
      (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))]

theorem Plane.bound {d : Plane} {x y e : ℝ} {l r b t : ℤ} {neg : Bool}
    (test : d.rectangle neg l r b t = true) (hp : d.paid x y e)
    (hl : (l:ℝ) ≤ x) (hr : x ≤ r) (hb : (b:ℝ) ≤ y) (ht : y ≤ t) :
    x^2+y^2 ≤ e := by
  simp only [rectangle,Bool.and_eq_true] at test
  obtain ⟨⟨⟨lb,rb⟩,lt⟩,rt⟩ := test
  let s : ℤ := if neg then -1 else 1
  have vert (u v : ℤ) (h : d.corner neg u v = true) :
      (u:ℝ)^2+((v:ℝ)^2+d.c-(s:ℝ)*d.b*v) ≤ (s:ℝ)*d.a*u := by
    have h1 : u^2+v^2+(d.c:ℤ) ≤ s*(d.a*u+d.b*v) := of_decide_eq_true h
    have h2 : (u:ℝ)^2+(v:ℝ)^2+d.c ≤ (s:ℝ)*(d.a*u+d.b*v) := by exact_mod_cast h1
    linarith only [h2]
  have along (v : ℤ) (hv : d.corner neg l v = true) (hw : d.corner neg r v = true) :
      (v:ℝ)^2+(x^2+d.c-(s:ℝ)*d.a*x) ≤ (s:ℝ)*d.b*v := by
    linarith only [chord hl hr (vert _ _ hv) (vert _ _ hw)]
  have he := chord hb ht (along _ lb rb) (along _ lt rt)
  have h1 : (s:ℝ)*(d.a*x+d.b*y) ≤ e+d.c := by
    unfold paid at hp
    cases neg
    · simpa [s] using (le_abs_self _).trans hp
    · simpa [s] using (neg_le_abs _).trans hp
  linarith only [he,h1]

inductive Plan where
  | box (i : ℕ) (neg : Bool)
  | zero
  | splitX (cut : ℤ) (a b : Plan)
  | splitY (cut : ℤ) (a b : Plan)

def Plan.check (L : List Plane) : Plan → ℤ → ℤ → ℤ → ℤ → Bool
  | .box i neg, l,r,b,t => match L[i]? with
    | .some d => d.rectangle neg l r b t
    | .none => false
  | .zero, l,r,b,t =>
    decide (-2400 ≤ l) && decide (r ≤ 2400) && decide (-2400 ≤ b) && decide (t ≤ 2400)
  | .splitX u f g, l,r,b,t => check L f l u b t && check L g u r b t
  | .splitY u f g, l,r,b,t => check L f l r b u && check L g l r u t

def Central (x y e : ℝ) : Prop := x^2+y^2 ≤ 11520000 → x^2+y^2 ≤ e

theorem Plan.sound {L : List Plane} {x y e : ℝ} (pay : ∀ d ∈ L, Plane.paid d x y e)
    (hz : Central x y e) (a : Plan) {l r b t : ℤ} (hc : check L a l r b t = true)
    (hl : (l:ℝ) ≤ x) (hr : x ≤ r) (hb : (b:ℝ) ≤ y) (ht : y ≤ t) :
    x^2+y^2 ≤ e := by
  induction a generalizing l r b t with
  | box i neg =>
    rw [check] at hc
    cases ho : L[i]? with
    | none => simp [ho] at hc
    | some d =>
      simp only [ho] at hc
      exact Plane.bound hc (pay d (List.mem_of_getElem? ho)) hl hr hb ht
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hc
    have mx : -2400 ≤ x := le_trans (by exact_mod_cast h1) hl
    have nx : x ≤ 2400 := hr.trans (by exact_mod_cast h2)
    have my : -2400 ≤ y := le_trans (by exact_mod_cast h3) hb
    have ny : y ≤ 2400 := ht.trans (by exact_mod_cast h4)
    apply hz
    nlinarith only [mul_nonneg (sub_nonneg.mpr mx) (sub_nonneg.mpr nx),
      mul_nonneg (sub_nonneg.mpr my) (sub_nonneg.mpr ny)]
  | splitX u _ _ i j =>
    simp only [check,Bool.and_eq_true] at hc
    exact (le_total x (u:ℝ)).elim (fun h => i hc.1 hl h hb ht) (fun h => j hc.2 h hr hb ht)
  | splitY u _ _ i j =>
    simp only [check,Bool.and_eq_true] at hc
    exact (le_total y (u:ℝ)).elim (fun h => i hc.1 hl hr hb h) (fun h => j hc.2 hl hr h ht)

end Impact.Rank
