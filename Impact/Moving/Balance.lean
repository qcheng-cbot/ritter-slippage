import Impact.Moving.Freeze
/-! The secants enter the two kernel directions in opposite order.
Multiplying by the other secant gives the same coefficient on each. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

open Strict

theorem balance {A B θ j p q x y C m : ℝ} (hm : 0 < m) (ha : m ≤ A) (hb : m ≤ B)
    (hθ : 0 ≤ θ) (hc : 0 ≤ C) (hp : |θ*p-B*x| ≤ C) (hq : |θ*q-A*y| ≤ C)
    (hs : (A*j)*p + (B*j)*q ≤ 0) :
    j*(x+y) ≤ 2*C/m*|j| := by
  have hA := hm.trans_le ha
  have hB := hm.trans_le hb
  have hj (r : ℝ) (hr : |r| ≤ C) : -j*r ≤ |j| * C := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hu := mul_le_mul_of_nonneg_left (hj _ hp) hA.le
  have hv := mul_le_mul_of_nonneg_left (hj _ hq) hB.le
  have he : A*B*(j*(x+y)) ≤ (A+B)*(C*|j|) := by
    linarith only [hu,hv,mul_nonpos_of_nonneg_of_nonpos hθ hs]
  apply le_of_mul_le_mul_left _ (mul_pos hA hB)
  apply he.trans
  rw [div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ hm]
  have hh := mul_nonneg hc (abs_nonneg j)
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hB.le) hh,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA.le) hh]

variable {b v : ℝ → ℝ} {c r h t A : ℝ}

theorem Flag.freeze_nice (hb : Flag b) (hv : Nice v) (c r t A : ℝ) :
    Nice (freeze b v c r t A) :=
  ((Nice.const _).mul hv).sub ((Nice.const _).mul (hb.local _ _).nice)

theorem Flag.future_eq (hb : Flag b) (hv : Nice v) (c r t A u : ℝ) :
    future (freeze b v c r t A) u =
    cut c r t * future v u - A * future (localize b c r) u := by
  unfold freeze
  rw [future_sub ((Nice.const _).mul hv) ((Nice.const _).mul (hb.local _ _).nice)]
  simp only [future, mul_left_comm (G _),Cell.mass_mul]

theorem Flag.past_eq (hb : Flag b) (hv : Nice v) (c r t A u : ℝ) :
    past (freeze b v c r t A) u =
    cut c r t * past v u - A * past (localize b c r) u := by
  have hg := (hb.local c r).nice
  simp only [past,freeze,mul_sub,mul_left_comm (G _),Cell.mass]
  rw [integral_sub ((mult_ig (G_intL unit u) hv).const_mul (cut c r t))
    ((mult_ig (G_intL unit u) hg).const_mul A),integral_const_mul,integral_const_mul]

def Δ (v : ℝ → ℝ) (t w : ℝ) := v w-v t

theorem Flag.matched {x z : ℝ → ℝ} {w B K M m d : ℝ} (hb : Flag b) (hx : Nice x)
    (hz : Nice z) (ht : d ≤ t) (hw : d ≤ 1-w) (h : t ≤ w) (hd : 0 < d)
    (hr : 0 < r) (hM : 0 < M) (hm : 0 < m) (hK : 0 ≤ K)
    (hxt : |x t| ≤ M) (hzt : |z t| ≤ M) (ha : m ≤ A) (ha' : |A| ≤ 2*M)
    (hc : m ≤ B) (hc' : |B| ≤ 2*M) (hne : b w ≠ b t)
    (hA : x w-x t = A*(b w-b t)) (hB : z w-z t = B*(b w-b t))
    (h1 : Same b x K t) (h2 : Same b x K w) (h3 : Same b z K t) (h4 : Same b z K w)
    (hs : (x w-x t)*Δ (past z) t w + (z w-z t)*Δ (future x) t w ≤ 0) (c : ℝ) :
    (b w-b t)*Δ (even (localize b c r)) t w ≤
    (2*allowance d (charge M K r)/m)*(w-t)*|b w-b t| := by
  have hl := lip_pos hr
  have hp : 0 < charge M K r := by unfold charge;positivity
  have hq := G_nn d
  have hu := (hb.frozen hr hM hxt hne ha' hA h1 h2 hK h (Or.inr rfl) c).future
    (hb.freeze_nice hx _ _ _ _) (hd.le.trans ht) h hd hw hp
  have hv := (hb.frozen hr hM hzt hne hc' hB h3 h4 hK h (Or.inl rfl) c).past
    (hb.freeze_nice hz _ _ _ _) (by linarith) h hd ht hp
  rw [hb.future_eq hx,hb.future_eq hx,sub_sub_sub_comm,←mul_sub,←mul_sub] at hu
  rw [hb.past_eq hz,hb.past_eq hz,sub_sub_sub_comm,←mul_sub,←mul_sub] at hv
  rw [hA,hB] at hs
  have hE : Δ (even (localize b c r)) t w =
      Δ (past (localize b c r)) t w + Δ (future (localize b c r)) t w := by
    simp only [Δ,parts (hb.local c r).nice];ring
  rw [hE,div_mul_eq_mul_div,mul_assoc 2]
  have hi : 0 ≤ allowance d (charge M K r)*(w-t) :=
    mul_nonneg (by unfold allowance;positivity) (sub_nonneg.mpr h)
  exact balance hm ha hc (cut_nn _ _ _) hi hv hu hs

end Impact.Moving
