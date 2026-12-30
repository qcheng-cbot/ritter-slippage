import Impact.Rank.Forms
/-! Exact evaluations of the price, the weight and linear interpolation
in homogeneous fourth-root coordinates. -/
noncomputable section
namespace Impact.Rank
open Gap Gap.Panels Packed

def weight (n q : Packed) :=
  (elevation n q).sc (10^10)

def line (l r : ℕ) (w n : Packed) (a b : ℤ) :=
  ((w.pow 4).sc (a*(r:ℤ)^4-b*(l:ℤ)^4)).add (n.sc (b-a))

def delta (l r : ℕ) (w : Packed) :=
  (w.pow 4).sc ((r:ℤ)^4-(l:ℤ)^4)

variable {k l r : ℕ} {u v t s : ℝ} {n q y p w : Packed}

theorem weight_ok (ht : t ∈ unit.closed)
    (hn : Holds k u v 4 n (s^4*t)) (hq : Holds k u v 4 q (s^4*(1-t))) :
    Holds k u v 132 (weight n q) ((s^40*10000000000*baseline t)^2*s^52*amp t) := by
  have h := (elevation_ok hn hq).sc (10^10)
  convert h using 1
  push_cast
  linear_combination s^132*(10000000000:ℝ)^2*(amp_mul t ht)

theorem line_ok (h : Window l r t) (hw : Holds k u v 1 w 1)
    (hn : Holds k u v 4 n ((T:ℝ)^4*t)) (a b : ℤ) :
    Holds k u v 4 (line l r w n a b) (span l r * arc l r t a b) := by
  have hh := ((hw.pow 4).sc (a*(r:ℤ)^4-b*(l:ℤ)^4)).add (hn.sc (b-a))
  rw [h.arc_eq]
  convert hh using 1
  push_cast
  ring

theorem delta_ok (hw : Holds k u v 1 w 1) (l r : ℕ) :
    Holds k u v 4 (delta l r w) (span l r) := by
  have hh := (hw.pow 4).sc ((r:ℤ)^4-(l:ℤ)^4)
  convert hh using 1
  unfold span
  push_cast
  ring

theorem pnq {z : Packed} {x : ℝ} (he : x^4=t)
    (hz : Holds k u v 1 z (s*x)) (hy : Holds k u v 1 y s) :
    Holds k u v 4 (z.pow 4) (s^4*t) ∧
    Holds k u v 4 ((y.pow 4).sub (z.pow 4)) (s^4*(1-t)) := by
  have hn := hz.pow 4
  rw [mul_pow,he] at hn
  refine ⟨hn,?_⟩
  convert (hy.pow 4).sub hn using 1
  ring

def cubic (l r : ℕ) (w n : Packed) (a b : ℤ) :=
  ((w.pow 3).sc (a*(r:ℤ)^3-b*(l:ℤ)^3)).add (n.sc (b-a))

def diff3 (l r : ℕ) (w : Packed) :=
  (w.pow 3).sc ((r:ℤ)^3-(l:ℤ)^3)

theorem cubic_ok (h : Window l r t) (hw : Holds k u v 1 w 1)
    (hn : Holds k u v 3 n ((cubeScale:ℝ)*pow34 t)) (a b : ℤ) :
    Holds k u v 3 (cubic l r w n a b) (span3 l r * lineW l r t a b) := by
  have hh := ((hw.pow 3).sc (a*(r:ℤ)^3-b*(l:ℤ)^3)).add (hn.sc (b-a))
  rw [h.lineW_eq]
  convert hh using 1
  push_cast
  ring

theorem diff3_ok (hw : Holds k u v 1 w 1) (l r : ℕ) :
    Holds k u v 3 (diff3 l r w) (span3 l r) := by
  have hh := (hw.pow 3).sc ((r:ℤ)^3-(l:ℤ)^3)
  convert hh using 1
  unfold span3
  push_cast
  ring

theorem Window.pow_three {z : Packed} (h : Window l r t)
    (hz : Holds k u v 1 z ((T:ℝ)*fourth t)) :
    Holds k u v 3 (z.pow 3) ((cubeScale:ℝ)*pow34 t) := by
  rw [cube_eq,←root3 h.pos.le,←mul_pow]
  exact hz.pow 3

end Impact.Rank
