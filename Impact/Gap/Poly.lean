import Impact.Basic
/-!
A small integer polynomial checker. A coefficient is a difference
of naturals. The algorithm retains the coefficients up through degree four
at the left endpoint exactly and propagates a lower bound for the rest.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

structure Z where
  a : ℕ
  b : ℕ

namespace Z

def val (x : Z) : ℝ := (x.a:ℝ) - x.b
def plus (x y : Z) : Z := ⟨x.a+y.a,x.b+y.b⟩
def scale (r : ℕ) (x : Z) : Z := ⟨r*x.a,r*x.b⟩
def neg (x : Z) : Z := ⟨x.b,x.a⟩
def ok (x : Z) := decide (x.b ≤ x.a)
def low (l r : ℕ) (x : Z) := if x.ok then scale l x else scale r x

@[simp] theorem plus_val (x y : Z) : (plus x y).val = x.val + y.val := by
  simp only [val,plus,Nat.cast_add];ring

@[simp] theorem scale_val (n : ℕ) (x : Z) : (scale n x).val = n*x.val := by
  simp only [val,scale,Nat.cast_mul];ring

@[simp] theorem neg_val (x : Z) : x.neg.val = -x.val := by simp [val,neg]

theorem nn {x : Z} : x.ok = true ↔ 0 ≤ x.val := by simp [ok,val,sub_nonneg]

theorem low_val {l r : ℕ} {t : ℝ} (hl : l ≤ t) (hr : t ≤ r) (x : Z) :
    (low l r x).val ≤ t*x.val := by
  rw [low]
  split
  next h => rw [scale_val]; exact mul_le_mul_of_nonneg_right hl (nn.mp h)
  next h => rw [scale_val]; exact mul_le_mul_of_nonpos_right hr (le_of_not_ge (mt nn.mpr h))

end Z

abbrev Poly := List Z
namespace Poly

def ev : Poly → ℝ → ℝ
  | [], _ => 0
  | a::p, t => a.val + t*ev p t

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => a.plus b :: add p q

def sc (n : ℕ) (p : Poly) := p.map (Z.scale n)
def minus (p : Poly) := p.map Z.neg
def shift (p : Poly) : Poly := ⟨0,0⟩ :: p

theorem ev_add (p q : Poly) (t : ℝ) : ev (add p q) t = ev p t + ev q t := by
  induction p generalizing q with
  | nil => simp [ev,add]
  | cons a p ih =>
    cases q with
    | nil => simp [ev,add]
    | cons b q => rw [add,ev,ev,ev,Z.plus_val,ih];ring

theorem ev_sc (n : ℕ) (p : Poly) (t : ℝ) : ev (sc n p) t = n * ev p t := by
  induction p with
  | nil => simp [ev,sc]
  | cons a p ih =>
    change ev (Z.scale n a :: sc n p) t = _
    rw [ev,Z.scale_val,ih,ev];ring

theorem ev_minus (p : Poly) (t : ℝ) : ev (minus p) t = -ev p t := by
  induction p with
  | nil => simp [ev,minus]
  | cons a p ih =>
    change ev (a.neg :: minus p) t = _
    rw [ev,Z.neg_val,ih,ev];ring

theorem ev_shift (p : Poly) (t : ℝ) : ev (shift p) t = t * ev p t := by
  simp [shift,ev,Z.val]

structure Taylor where
  a : Z
  b : Z
  c : Z
  d : Z
  e : Z
  f : Z

def recenter (l r : ℕ) : Poly → Taylor
  | [] => ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩
  | x::p =>
    let z := recenter l r p
    ⟨x.plus (z.a.scale l), z.a.plus (z.b.scale l), z.b.plus (z.c.scale l),
      z.c.plus (z.d.scale l), z.d.plus (z.e.scale l), z.e.plus (z.f.low l r)⟩

def fold (w : ℕ) (x y : Z) := x.plus (y.low 0 w)

def check (l r : ℕ) (p : Poly) : Bool :=
  let z := recenter l r p
  let h := fold (r-l)
  (h z.a (h z.b (h z.c (h z.d (h z.e z.f))))).ok

variable {l r : ℕ} {t : ℝ}

theorem recenter_le (hl : l ≤ t) (hr : t ≤ r) (p : Poly) :
    let z := recenter l r p
    let u := t-l
    z.a.val + u*(z.b.val + u*(z.c.val + u*(z.d.val + u*(z.e.val + u*z.f.val)))) ≤ ev p t := by
  induction p with
  | nil => simp [recenter,ev,Z.val]
  | cons x p ih =>
    let z := recenter l r p
    simp only [ev,recenter,Z.plus_val,Z.scale_val]
    have hp := mul_le_mul_of_nonneg_left ih (le_trans (Nat.cast_nonneg l) hl)
    have hq := mul_le_mul_of_nonneg_left (Z.low_val hl hr z.f)
      (pow_nonneg (sub_nonneg.mpr hl) 5)
    dsimp only [z] at hq
    linarith only [hp,hq]

theorem fold_le {v w : ℝ} {n : ℕ} (hl : 0 ≤ v) (hr : v ≤ n) (x : Z) {y : Z}
    (hy : y.val ≤ w) : (fold n x y).val ≤ x.val+v*w := by
  rw [fold,Z.plus_val]
  have hh : (↑(0:ℕ):ℝ) ≤ v := by simpa
  exact add_le_add le_rfl ((Z.low_val hh hr y).trans (mul_le_mul_of_nonneg_left hy hl))

theorem sound (hl : l ≤ t) (hr : t ≤ r) {p : Poly} (h : check l r p = true) :
    0 ≤ ev p t := by
  have hd : l ≤ r := by exact_mod_cast hl.trans hr
  have ha := sub_nonneg.mpr hl
  have hb : t-l ≤ (↑(r-l):ℝ) := by rw [Nat.cast_sub hd];linarith
  let z := recenter l r p
  exact (Z.nn.mp h).trans ((fold_le ha hb z.a (fold_le ha hb z.b
    (fold_le ha hb z.c (fold_le ha hb z.d (fold_le ha hb z.e (y:=z.f) le_rfl))))).trans
      (recenter_le hl hr p))

def checkList (p : Poly) (l : ℕ) : List ℕ → ℕ → Bool
  | [], u => check l u p
  | b::bs,u => check l b p && checkList p b bs u

theorem list_sound {p : Poly} {bs : List ℕ} (hl : l ≤ t) (hr : t ≤ r)
    (h : checkList p l bs r = true) : 0 ≤ ev p t := by
  induction bs generalizing l with
  | nil => exact sound hl hr h
  | cons b bs ih =>
    rw [checkList,Bool.and_eq_true] at h
    rcases le_total t (b:ℝ) with h1|h1
    · exact sound hl h1 h.1
    exact ih h1 h.2

end Poly
end Impact.Gap
