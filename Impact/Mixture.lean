import Impact.Model
import Impact.Grid
/-!
Local time sharing. A side trades at unsigned speed z² over fraction d.
The two sides may leave some of the cell idle.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


structure Side where
  d : ℝ
  z : ℝ
  dn : 0 ≤ d
  zn : 0 ≤ z

namespace Side

def p (w : Side) := w.d * w.z ^ 2
def q (w : Side) := w.d * w.z
def e (w : Side) := w.d * w.z ^ 4

theorem pn (w : Side) : 0 ≤ w.p := mul_nonneg w.dn (sq_nonneg _)
theorem qn (w : Side) : 0 ≤ w.q := mul_nonneg w.dn w.zn
theorem en (w : Side) : 0 ≤ w.e := mul_nonneg w.dn (by positivity)
theorem q_sq (w : Side) : w.q ^ 2 = w.d * w.p := by unfold p q; ring
theorem p_sq (w : Side) : w.p ^ 2 = w.d * w.e := by unfold p e; ring

def mul (w : Side) (z : ℝ) (hz : 0 ≤ z) : Side := ⟨w.d, z*w.z, w.dn, mul_nonneg hz w.zn⟩

end Side

structure Mix where
  buy : Side
  sell : Side
  space : buy.d + sell.d ≤ 1

namespace Mix

def x (w : Mix) := w.buy.p - w.sell.p
def z (w : Mix) := w.buy.q - w.sell.q
def a (w : Mix) := w.buy.e + w.sell.e
def b (w : Mix) := w.buy.p + w.sell.p
def cost (w : Mix) := w.a + w.b

theorem an (w : Mix) : 0 ≤ w.a := add_nonneg w.buy.en w.sell.en
theorem bn (w : Mix) : 0 ≤ w.b := add_nonneg w.buy.pn w.sell.pn
theorem cn (w : Mix) : 0 ≤ w.cost := add_nonneg w.an w.bn

theorem buy_le (w : Mix) : w.buy.d ≤ 1 := by linarith [w.space,w.sell.dn]
theorem sell_le (w : Mix) : w.sell.d ≤ 1 := by linarith [w.space,w.buy.dn]

def mul (w : Mix) (k : ℝ) (hk : 0 ≤ k) : Mix :=
  ⟨w.buy.mul k hk, w.sell.mul k hk, w.space⟩

end Mix

namespace Tiles
variable {ι κ : Type} [Fintype ι] [Fintype κ] (p : Grid ι) (w : ι → Mix)

def Balanced := ∑ i, (p.cell i).len * (w i).x = 0
def J := p.mat (fun i => (w i).x) (fun i => (w i).z)
def A := ∑ i, (p.cell i).len * (w i).a
def B := ∑ i, (p.cell i).len * (w i).b
def D := ∑ i, (p.cell i).len * (w i).cost

theorem D_eq : p.D w = p.A w + p.B w := by
  simp only [D,A,B,Mix.cost,mul_add,Finset.sum_add_distrib]
theorem A_nn : 0 ≤ p.A w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p.cell i).pos.le (w i).an
theorem B_nn : 0 ≤ p.B w :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p.cell i).pos.le (w i).bn
theorem D_nn : 0 ≤ p.D w := by rw [D_eq]; exact add_nonneg (p.A_nn w) (p.B_nn w)

theorem mat_mul (X Y : ι → ℝ) (a b : ℝ) :
    p.mat (fun i => a * X i) (fun j => b * Y j) = a * b * p.mat X Y := by
  simp only [mat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sum_bind (q : ∀ i, Tiles (p.cell i) κ) (x : ι → ℝ) :
    ∑ k, ((p.bind q).cell k).len * x k.1 = ∑ i, (p.cell i).len * x i := by
  rw [Fintype.sum_prod_type]
  simp only [bind, ← Finset.sum_mul, sum_len]

theorem mat_bind (q : ∀ i, Tiles (p.cell i) κ) (X Y : ι → ℝ) :
    (p.bind q).mat (fun k => X k.1) (fun k => Y k.1) = p.mat X Y := by
  simp only [mat, Fintype.sum_prod_type, bind]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_W_right, sum_W_left]

theorem balanced_mul (k : ℝ) (hk : 0 ≤ k) (hw : p.Balanced w) :
    p.Balanced (fun i => (w i).mul k hk) := by
  unfold Balanced at *
  rw [← mul_zero (k ^ 2), ← hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Mix.x,Mix.mul,Side.p,Side.mul]
  ring

theorem A_mul (k : ℝ) (hk : 0 ≤ k) :
    p.A (fun i => (w i).mul k hk) = k^4 * p.A w := by
  unfold A
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Mix.a,Mix.mul,Side.e,Side.mul]
  ring

theorem B_mul (k : ℝ) (hk : 0 ≤ k) :
    p.B (fun i => (w i).mul k hk) = k^2 * p.B w := by
  unfold B
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Mix.b,Mix.mul,Side.p,Side.mul]
  ring

theorem J_mul (k : ℝ) (hk : 0 ≤ k) :
    p.J (fun i => (w i).mul k hk) = k^3 * p.J w := by
  have hx : (fun i => ((w i).mul k hk).x) = (fun i => k^2 * (w i).x) := by
    ext i
    simp only [Mix.x,Mix.mul,Side.p,Side.mul]
    ring
  have hz : (fun i => ((w i).mul k hk).z) = (fun i => k * (w i).z) := by
    ext i
    simp only [Mix.z,Mix.mul,Side.q,Side.mul]
    ring
  unfold J
  rw [hx,hz,mat_mul, ← pow_succ]

end Tiles
end Impact
