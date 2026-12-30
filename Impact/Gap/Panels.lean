import Impact.Gap.Center
import Impact.Gap.Energy
/-! Pointwise tests for a linearly interpolated profile and support. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

structure Code where
  P : Poly
  Q : Poly
  F : Poly
  G : Poly
  D : ℕ

structure Profile (c : Code) where
  p : ℝ → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  den : 0 < (c.D:ℝ)
  ep : ∀ t ∈ unit.closed, Poly.ev c.P (S*t-M) = (c.D:ℝ)*(amp t*p t^2)
  eq : ∀ t ∈ unit.closed, Poly.ev c.Q (S*t-M) = (c.D:ℝ)*(amp t^2*p t^5)
  ef : ∀ t ∈ unit.closed, Poly.ev c.F (S*t-M) = (c.D:ℝ)*(((175:ℝ)/4)*f t*amp t*p t^2)
  eg : ∀ t : ℝ, Poly.ev c.G (S*t-M) = (c.D:ℝ)*(((105:ℝ)/4)*g t)
  pos : ∀ t ∈ unit.closed, 0 < p t
  cp : Continuous p
  left : Weak (leftP p) (fun t => ell t*f t)
  right : Weak (flip (q p)) (flip (fun t => ell (1-t)*g t))

def up (z : Line) (p : Poly) :=
  Poly.add (Poly.sc (z.a+z.b*M) p) (Poly.sc z.b (Poly.shift p))

def down (v : Line) (p : Poly) :=
  Poly.add (Poly.sc (v.a+v.b*M) p) (Poly.minus (Poly.sc v.b (Poly.shift p)))

def face (c : Code) (h : Ramp) (z v : Line) :=
  let top := Poly.add (Poly.sc (J*h.width) c.F) (Poly.minus (h.mult c.P))
  let left := Poly.add (Poly.sc Y top) (Poly.minus (Poly.sc (0*J*h.width) (up z c.Q)))
  Poly.add (down v left) (Poly.sc (J*Y*h.width) (up z c.G))

def foot (c : Code) (a : Ramp) (z : Line) :=
  Poly.add (Poly.sc (J*c.D*a.width) (up z [⟨1,0⟩])) (Poly.minus (Poly.sc Y (a.mult c.P)))

theorem up_ev (z : Line) (p : Poly) (X : ℝ) :
    Poly.ev (up z p) (X-M) = z.ev X * Poly.ev p (X-M) := by
  simp only [up,Poly.ev_add,Poly.ev_sc,Poly.ev_shift,Line.ev,Nat.cast_add,Nat.cast_mul];ring

theorem down_ev (v : Line) (p : Poly) (t : ℝ) :
    Poly.ev (down v p) (S*t-M) = v.ev (S*(1-t)) * Poly.ev p (S*t-M) := by
  simp only [down,Poly.ev_add,Poly.ev_sc,Poly.ev_shift,Poly.ev_minus,Line.ev,Nat.cast_add,Nat.cast_mul]
  rw [M_eq]; ring

variable {c : Code}

def score (r : Profile c) (H t z v : ℝ) :=
  v*((((175:ℝ)/4)*r.f t-H)*amp t*r.p t^2 - 0*z*amp t^2*r.p t^5) + z*(((105:ℝ)/4)*r.g t)

theorem on_strip {l m : ℕ} {t : ℝ} (hl : (l:ℝ) ≤ S*t) (hm : (S:ℝ)*t ≤ m)
    (h : m ≤ S) : t ∈ unit.closed := by
  have h0 := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg l).trans hl) Spos
  have he : (S:ℝ)*t ≤ S := hm.trans (by exact_mod_cast h)
  change t ∈ Icc (0:ℝ) 1
  exact ⟨h0,le_of_mul_le_mul_left (by simpa only [mul_one] using he) Spos⟩

theorem face_sound (r : Profile c) (h : Ramp) (z v : Line) {l m : ℕ} {t : ℝ}
    (hw : 0 < (h.width:ℝ)) (hl : (l:ℝ) ≤ S*t) (hm : (S:ℝ)*t ≤ m)
    (hr : m ≤ S) (he : safe l m (face c h z v) = true) :
    0 ≤ score r (h.atT t) t (z.ev (S*t)/Y) (v.ev (S*(1-t))/Y) := by
  have hj := Jpos
  have hy := Ypos
  have hd := r.den
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < c.D * (J:ℝ) * h.width * Y^2 by positivity)
  refine (safe_sound hl hm he).trans_eq ?_
  simp only [face,Poly.ev_add,Poly.ev_sc,Poly.ev_minus,up_ev,down_ev,Ramp.mult_ev,
    r.ep t (on_strip hl hm hr),r.eq t (on_strip hl hm hr),r.ef t (on_strip hl hm hr),r.eg,Nat.cast_mul,score,Ramp.atT]
  field_simp
  ring

theorem foot_sound (r : Profile c) (a : Ramp) (z : Line) {l m : ℕ} {t : ℝ}
    (hw : 0 < (a.width:ℝ)) (hl : (l:ℝ) ≤ S*t) (hm : (S:ℝ)*t ≤ m)
    (hr : m ≤ S) (he : safe l m (foot c a z) = true) :
    a.atT t * amp t*r.p t^2 ≤ z.ev (S*t)/Y := by
  have hj := Jpos
  have hy := Ypos
  have hd := r.den
  have hh := safe_sound hl hm he
  simp only [foot,Poly.ev_add,Poly.ev_sc,up_ev,Poly.ev_minus,Ramp.mult_ev,r.ep t (on_strip hl hm hr),Nat.cast_mul,
    Poly.ev,Z.val,Nat.cast_one,Nat.cast_zero] at hh
  unfold Ramp.atT
  field_simp
  apply le_of_mul_le_mul_left _ hd
  linarith only [hh]

theorem between {a b t u v : ℝ} (hl : a ≤ t) (hr : t ≤ b)
    (h1 : 0 ≤ u+v*a) (h2 : 0 ≤ u+v*b) : 0 ≤ u+v*t := by
  rcases le_total 0 v with h|h
  · linarith only [h1,mul_le_mul_of_nonneg_left hl h]
  · linarith only [h2,mul_le_mul_of_nonpos_left hr h]

theorem inside (r : Profile c) (h t : ℝ) {a b i j z v : ℝ}
    (ha : a ≤ z) (hb : z ≤ b) (hi : i ≤ v) (hj : v ≤ j)
    (h1 : 0 ≤ score r h t a i) (h2 : 0 ≤ score r h t a j)
    (h3 : 0 ≤ score r h t b i) (h4 : 0 ≤ score r h t b j) :
    0 ≤ score r h t z v := by
  have step (x : ℝ) (hx : 0 ≤ score r h t x i) (hx' : 0 ≤ score r h t x j) :
      0 ≤ score r h t x v := by
    unfold score at *
    linarith only [between (u:=x*(((105:ℝ)/4)*r.g t))
      (v:=(((175:ℝ)/4)*r.f t-h)*amp t*r.p t^2-0*x*amp t^2*r.p t^5) hi hj (by linarith only [hx]) (by linarith only [hx'])]
  have he := step a h1 h2
  have hf := step b h3 h4
  unfold score at he hf ⊢
  linarith only [between (u:=v*((((175:ℝ)/4)*r.f t-h)*amp t*r.p t^2)) (v:=((105:ℝ)/4)*r.g t-0*v*amp t^2*r.p t^5) ha hb
    (by linarith only [he]) (by linarith only [hf])]

end Panels
end Impact.Gap
