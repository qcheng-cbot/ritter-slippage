import Impact.Rank.Margin

/-! Certify that no common point can violate all the inequalities.
The planar coordinates can be transformed separately in every tile. -/
noncomputable section
namespace Impact.Cone
open Rank

structure Frame where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ

structure Tile where
  f : Frame
  d : Plane

def Frame.X (f : Frame) (x y : ℝ) := (f.p*x+f.q*y)/1000000
def Frame.Y (f : Frame) (x y : ℝ) := (f.r*x+f.s*y)/1000000

def Tile.missed (v : Tile) (x y : ℝ) : Prop :=
  let X := v.f.X x y
  let Y := v.f.Y x y
  |v.d.a*X+v.d.b*Y| < X^2+Y^2+v.d.c

theorem missed_of_paid {f : Frame} {d : Plane} {x y e : ℝ}
    (h : d.paid (scale * f.X x y) (scale * f.Y x y) (scale^2*e))
    (he : e < (f.X x y)^2+(f.Y x y)^2) :
    (Tile.mk f d).missed (scale*x) (scale*y) := by
  have hx : f.X (scale*x) (scale*y) = scale*f.X x y := by unfold Frame.X; ring
  have hy : f.Y (scale*x) (scale*y) = scale*f.Y x y := by unfold Frame.Y; ring
  simp only [Tile.missed,hx,hy]
  refine lt_of_le_of_lt h ?_
  linarith only [mul_lt_mul_of_pos_left he (show (0:ℝ) < scale^2 by norm_num [scale])]

theorem Tile.mirror {v : Tile} {x y : ℝ} (h : v.missed x y) : v.missed (-x) (-y) := by
  have hx : v.f.X (-x) (-y) = -v.f.X x y := by unfold Frame.X; ring
  have hy : v.f.Y (-x) (-y) = -v.f.Y x y := by unfold Frame.Y; ring
  unfold missed
  dsimp only
  rw [hx,hy,neg_sq,neg_sq,mul_neg,mul_neg,←neg_add,abs_neg]
  exact h

def Tile.corner (v : Tile) (neg : Bool) (x y : ℤ) :=
  let a := if neg then (-1000000:ℤ) else 1000000
  let X := v.f.p*x+v.f.q*y
  let Y := v.f.r*x+v.f.s*y
  decide (X^2+Y^2+(1000000000000:ℤ)*v.d.c ≤ a*(v.d.a*X+v.d.b*Y))

def Tile.test (v : Tile) (neg : Bool) (l r b t : ℤ) :=
  v.corner neg l b && v.corner neg r b && v.corner neg l t && v.corner neg r t

def inside (d : Plane) (a x y : ℝ) : Prop :=
  x^2+y^2+1000000000000*d.c ≤ a*(d.a*x+d.b*y)

private theorem chord {d : Plane} {a l r x A B C D : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (pl : inside d a (A*l+B) (C*l+D)) (pr : inside d a (A*r+B) (C*r+D)) :
    inside d a (A*x+B) (C*x+D) := by
  rcases (hl.trans hr).eq_or_lt with h|h
  · rwa [← show l = x from hl.antisymm (hr.trans h.ge)]
  unfold inside at pl pr ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [mul_le_mul_of_nonneg_left pl (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left pr (sub_nonneg.mpr hl),
    mul_nonneg (add_nonneg (sq_nonneg A) (sq_nonneg C))
      (mul_nonneg (sub_nonneg.mpr (hl.trans hr))
        (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)))]

theorem Tile.bound {v : Tile} {x y : ℝ} {l r b t : ℤ} {neg : Bool}
    (test : v.test neg l r b t = true) (hp : v.missed x y)
    (hl : (l:ℝ) ≤ x) (hr : x ≤ r) (hb : (b:ℝ) ≤ y) (ht : y ≤ t) : False := by
  simp only [Tile.test,Bool.and_eq_true] at test
  obtain ⟨⟨⟨lb,rb⟩,lt⟩,rt⟩ := test
  let s : ℤ := if neg then -1000000 else 1000000
  have vert (u w : ℤ) (h : v.corner neg u w = true) :
      inside v.d s ((v.f.p:ℝ)*u+v.f.q*w) (v.f.r*u+v.f.s*(w:ℝ)) := by
    have h1 : (v.f.p*u+v.f.q*w)^2+(v.f.r*u+v.f.s*w)^2+(1000000000000:ℤ)*v.d.c ≤
        s*(v.d.a*(v.f.p*u+v.f.q*w)+v.d.b*(v.f.r*u+v.f.s*w)) := of_decide_eq_true h
    unfold inside
    exact_mod_cast h1
  have along (w : ℤ) (hv : v.corner neg l w = true) (hw : v.corner neg r w = true) :
      inside v.d s (v.f.q*(w:ℝ)+v.f.p*x) (v.f.s*(w:ℝ)+v.f.r*x) := by
    rw [add_comm,add_comm (v.f.s*(w:ℝ))]
    exact chord hl hr (vert _ _ hv) (vert _ _ hw)
  have he := chord hb ht (along _ lb rb) (along _ lt rt)
  rw [add_comm,add_comm (v.f.s*y)] at he
  unfold inside at he
  simp only [missed,abs_lt,Frame.X,Frame.Y] at hp
  cases neg
  · norm_num [s] at he
    linarith only [he,hp.2]
  · norm_num [s] at he
    linarith only [he,hp.1]

def check (L : List Tile) : Plan → ℤ → ℤ → ℤ → ℤ → Bool
  | .box i neg, l,r,b,t => match L[i]? with
    | .some d => d.test neg l r b t
    | .none => false
  | .zero, l,r,b,t =>
    decide (-2400 ≤ l) && decide (r ≤ 2400) && decide (-2400 ≤ b) && decide (t ≤ 2400)
  | .splitX u f g, l,r,b,t => check L f l u b t && check L g u r b t
  | .splitY u f g, l,r,b,t => check L f l r b u && check L g l r u t

theorem sound {L : List Tile} {x y : ℝ} (pay : ∀ d ∈ L, Tile.missed d x y)
    (hz : 11520000 < x^2+y^2) (a : Plan) {l r b t : ℤ} (hc : check L a l r b t = true)
    (hl : (l:ℝ) ≤ x) (hr : x ≤ r) (hb : (b:ℝ) ≤ y) (ht : y ≤ t) :
    False := by
  induction a generalizing l r b t with
  | box i neg =>
    rw [check] at hc
    cases ho : L[i]? with
    | none => simp [ho] at hc
    | some d =>
      simp only [ho] at hc
      exact Tile.bound hc (pay d (List.mem_of_getElem? ho)) hl hr hb ht
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hc
    have mx : -2400 ≤ x := le_trans (by exact_mod_cast h1) hl
    have nx : x ≤ 2400 := hr.trans (by exact_mod_cast h2)
    have my : -2400 ≤ y := le_trans (by exact_mod_cast h3) hb
    have ny : y ≤ 2400 := ht.trans (by exact_mod_cast h4)
    apply hz.not_ge
    nlinarith only [mul_nonneg (sub_nonneg.mpr mx) (sub_nonneg.mpr nx),
      mul_nonneg (sub_nonneg.mpr my) (sub_nonneg.mpr ny)]
  | splitX u _ _ i j =>
    simp only [check,Bool.and_eq_true] at hc
    exact (le_total x (u:ℝ)).elim (fun h => i hc.1 hl h hb ht) (fun h => j hc.2 h hr hb ht)
  | splitY u _ _ i j =>
    simp only [check,Bool.and_eq_true] at hc
    exact (le_total y (u:ℝ)).elim (fun h => i hc.1 hl hr hb h) (fun h => j hc.2 hl hr h ht)

def whole (L : List Tile) (a : Plan) :=
  check L a (-101000000000) 101000000000 0 101000000000

theorem complete {L : List Tile} {a : Plan} {x y : ℝ} (hc : whole L a = true)
    (hp : ∀ d ∈ L, Tile.missed d (scale*x) (scale*y)) (hn : ¬ Exterior x y) : False := by
  unfold Exterior at hn
  push Not at hn
  let X : ℝ := scale*x
  let Y : ℝ := scale*y
  have r : X^2+Y^2 = scale^2*(x^2+y^2) := by unfold X Y; ring
  have s : (11520000:ℝ) < X^2+Y^2 := r.symm ▸ hn.1
  have t : X^2+Y^2 < 101000000*10000000^2 := r.symm ▸ hn.2
  have bx : -101000000000 ≤ X ∧ X ≤ 101000000000 := by
    constructor <;> nlinarith only [t,sq_nonneg Y]
  have by' : -101000000000 ≤ Y ∧ Y ≤ 101000000000 := by
    constructor <;> nlinarith only [t,sq_nonneg X]
  rcases le_total 0 Y with h|h
  · exact sound hp s a hc (by norm_num; exact bx.1) (by norm_num; exact bx.2)
      (by norm_num; exact h) (by norm_num; exact by'.2)
  · have hz : 11520000 < (-X)^2+(-Y)^2 := by simpa using s
    have hp' : ∀ d ∈ L, Tile.missed d (-X) (-Y) := fun _ hd => Tile.mirror (hp _ hd)
    exact sound hp' hz a hc (by norm_num; linarith [bx.2]) (by norm_num; linarith [bx.1])
      (by norm_num; linarith) (by norm_num; linarith [by'.1])

end Impact.Cone
