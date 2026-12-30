import Impact.Gap.Lines
import Impact.Gap.Weak
/-! Evaluate polynomials around the midpoint, using a nonnegative
variable on either side. This keeps interval overestimates small. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

namespace Poly

def mirror : Poly → Poly
  | [] => []
  | a::p => a :: minus (mirror p)

theorem mirror_ev (p : Poly) (x : ℝ) : ev (mirror p) x = ev p (-x) := by
  induction p with
  | nil => simp [ev,mirror]
  | cons a p ih => rw [mirror,ev,ev_minus,ih,ev];ring

end Poly

namespace Panels

def T : ℕ := 10^7
def S : ℕ := T^4
def M : ℕ := S/2
def J : ℕ := 10^24
def Y : ℕ := 10^48

theorem Tpos : 0 < (T:ℝ) := by norm_num [T]
theorem Spos : 0 < (S:ℝ) := by norm_num [S,T]
theorem M_eq : (S:ℝ) = 2*M := by norm_num [M,S,T]
theorem Jpos : 0 < (J:ℝ) := by norm_num [J]
theorem Ypos : 0 < (Y:ℝ) := by norm_num [Y]

def safe (l r : ℕ) (p : Poly) :=
  if r ≤ M then Poly.check (M-r) (M-l) (Poly.mirror p)
  else decide (M ≤ l) && Poly.check (l-M) (r-M) p

theorem safe_sound {l r : ℕ} {t : ℝ} {p : Poly}
    (hl : (l:ℝ) ≤ t) (hr : t ≤ (r:ℝ)) (h : safe l r p = true) : 0 ≤ Poly.ev p (t-M) := by
  have h0 : l ≤ r := by exact_mod_cast hl.trans hr
  unfold safe at h
  split at h
  next he =>
    have h1 : (↑(M-r):ℝ) ≤ M-t := by rw [Nat.cast_sub he];linarith
    have h2 : (M:ℝ)-t ≤ ↑(M-l) := by rw [Nat.cast_sub (h0.trans he)];linarith
    simpa only [Poly.mirror_ev,neg_sub] using Poly.sound h1 h2 h
  next =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact Poly.sound (by rw [Nat.cast_sub h.1];exact sub_le_sub_right hl _)
      (by rw [Nat.cast_sub (h.1.trans h0)];exact sub_le_sub_right hr _) h.2

structure Ramp where
  l : ℕ
  r : ℕ
  a : Z
  b : Z

namespace Ramp
def width (h : Ramp) := h.r-h.l
def num (h : Ramp) (X : ℝ) := ((h.r:ℝ)-X)*h.a.val + (X-h.l)*h.b.val
def atT (h : Ramp) (t : ℝ) := h.num (S*t) / ((J:ℝ)*h.width)
def offset (h : Ramp) := ((h.a.scale h.r).plus (h.b.scale h.l).neg).plus
  ((h.b.plus h.a.neg).scale M)
def sc (a : Z) (p : Poly) := Poly.add (Poly.sc a.a p) (Poly.minus (Poly.sc a.b p))
def mult (h : Ramp) (p : Poly) :=
  Poly.add (sc h.offset p) (sc (h.b.plus h.a.neg) (Poly.shift p))

theorem sc_ev (a : Z) (p : Poly) (X : ℝ) :
    Poly.ev (sc a p) X = a.val * Poly.ev p X := by
  simp only [sc,Poly.ev_add,Poly.ev_sc,Poly.ev_minus,Z.val];ring

theorem mult_ev (h : Ramp) (p : Poly) (X : ℝ) :
    Poly.ev (mult h p) (X-M) = h.num X * Poly.ev p (X-M) := by
  simp only [mult,Poly.ev_add,sc_ev,Poly.ev_shift,num,offset,Z.plus_val,Z.scale_val,Z.neg_val]
  ring

end Ramp

end Panels
end Impact.Gap
