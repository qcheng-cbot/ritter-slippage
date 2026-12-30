import Impact.Threshold
/-!
Eliminate the common scale of the speeds. Each table has a price equal
to the best threshold it can certify under all positive rescalings.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Mix
theorem b_sq (w : Mix) : w.b ^ 2 ≤ w.a := by
  have hh : w.b ^ 2 ≤ (w.buy.d + w.sell.d) * w.a := by
    simp only [b,a,Side.p,Side.e]
    have he := mul_nonneg (mul_nonneg w.buy.dn w.sell.dn)
      (sq_nonneg (w.buy.z^2 - w.sell.z^2))
    linarith
  exact hh.trans (mul_le_of_le_one_left w.an w.space)

theorem x_abs (w : Mix) : |w.x| ≤ w.b := by
  unfold x b
  exact abs_sub_le_iff.2 ⟨by linarith [w.sell.pn],by linarith [w.buy.pn]⟩

theorem x_sq (w : Mix) : w.x^2 ≤ w.a := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) w.x_abs 2).trans w.b_sq

theorem z_sq (w : Mix) : w.z^2 ≤ w.b := by
  have h1 := mul_le_of_le_one_left w.buy.pn w.buy_le
  have h2 := mul_le_of_le_one_left w.sell.pn w.sell_le
  unfold z b
  nlinarith [w.buy.q_sq,w.sell.q_sq,mul_nonneg w.buy.qn w.sell.qn]

end Mix
namespace Tiles
variable {ι : Type} [Fintype ι] (p : Grid ι) (w : ι → Mix)

def price := max 0 (-p.J w / (2 * Real.sqrt (p.A w) * Real.sqrt (p.B w)))

theorem price_nn : 0 ≤ p.price w := le_max_left _ _

theorem J_zero (h : p.A w = 0 ∨ p.B w = 0) : p.J w = 0 := by
  have hx : ∀ i, (w i).x = 0 := by
    intro i
    rcases h with h|h
    · have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (p.cell j).pos.le (w j).an)).mp h i (Finset.mem_univ _)
      have ha := (mul_eq_zero.mp he).resolve_left (p.cell i).pos.ne'
      nlinarith [(w i).x_sq]
    · have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (p.cell j).pos.le (w j).bn)).mp h i (Finset.mem_univ _)
      have hb := (mul_eq_zero.mp he).resolve_left (p.cell i).pos.ne'
      exact abs_nonpos_iff.mp ((w i).x_abs.trans_eq hb)
  simp only [J,mat,hx,mul_zero,zero_mul,Finset.sum_const_zero]

theorem price_lower (hw : p.Balanced w) : p.price w ≤ threshold := by
  apply max_le threshold_nn
  rcases (p.A_nn w).eq_or_lt with he|ha
  · rw [← he,Real.sqrt_zero,mul_zero,zero_mul, div_zero]
    exact threshold_nn
  rcases (p.B_nn w).eq_or_lt with he|hb
  · rw [← he,Real.sqrt_zero,mul_zero, div_zero]
    exact threshold_nn
  let x := Real.sqrt (p.A w)
  let y := Real.sqrt (p.B w)
  have hx : 0 < x := Real.sqrt_pos.2 ha
  have hy : 0 < y := Real.sqrt_pos.2 hb
  have hx2 : x^2 = p.A w := Real.sq_sqrt ha.le
  have hy2 : y^2 = p.B w := Real.sq_sqrt hb.le
  have hk := div_pos hy hx
  have hh := threshold_safe.table p _ (p.balanced_mul w _ hk.le hw)
  rw [D_eq, J_mul,A_mul,B_mul,← hx2,← hy2] at hh
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hx) hy)).2
  change -p.J w ≤ threshold * (2 * x * y)
  have he : (y/x)^3 * p.J w + threshold * ((y/x)^4 * x^2 + (y/x)^2 * y^2) =
      (y/x)^3 * (p.J w + threshold * (2*x*y)) := by field_simp; ring
  rw [he] at hh
  linarith only [nonneg_of_mul_nonneg_right hh (pow_pos hk 3)]

theorem price_bound {s : ℝ} (h : p.price w ≤ s) (k : ℝ) (hk : 0 ≤ k) :
    0 ≤ k * p.J w + s * (k^2 * p.A w + p.B w) := by
  have hs := (p.price_nn w).trans h
  have hz : -p.J w ≤ s * (2 * Real.sqrt (p.A w) * Real.sqrt (p.B w)) := by
    rcases (p.A_nn w).eq_or_lt with he|ha
    · rw [p.J_zero w (Or.inl he.symm),← he, Real.sqrt_zero, neg_zero, mul_zero,zero_mul,mul_zero]
    rcases (p.B_nn w).eq_or_lt with he|hb
    · rw [p.J_zero w (Or.inr he.symm),← he, Real.sqrt_zero, neg_zero, mul_zero,mul_zero]
    exact (div_le_iff₀ (by positivity)).1 ((le_max_right _ _).trans h)
  have ha : k * (2 * Real.sqrt (p.A w) * Real.sqrt (p.B w)) ≤ k^2 * p.A w + p.B w := by
    have he := sq_nonneg (k * Real.sqrt (p.A w) - Real.sqrt (p.B w))
    rw [sub_sq,mul_pow,Real.sq_sqrt (p.A_nn w),Real.sq_sqrt (p.B_nn w)] at he
    linarith only [he]
  linarith only [mul_le_mul_of_nonneg_left hz hk, mul_le_mul_of_nonneg_left ha hs]

theorem price_cost {s : ℝ} (h : p.price w ≤ s) :
    0 ≤ p.J w + s * p.D w := by
  rw [p.D_eq]
  simpa only [one_pow,one_mul] using p.price_bound w h 1 zero_le_one

end Tiles
end Impact
