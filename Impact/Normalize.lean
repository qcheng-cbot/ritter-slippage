import Impact.Price
/-!
Normalize each sign to unit unweighted volume on a uniform mesh.
A lower bound on the normalized denominator turns an absolute error into
a relative one, even for strategies of arbitrarily small scale.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Tiles.variance (p : Grid ι) (w : ι → Mix) : p.B w ^ 2 ≤ p.A w := by
  have hh : ∑ i, (p.cell i).len * (2 * p.B w * (w i).b - p.B w ^ 2) ≤ p.A w :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by nlinarith [(w i).b_sq, sq_nonneg ((w i).b - p.B w)]) (p.cell i).pos.le
  have he : ∑ i, (p.cell i).len * (2 * p.B w * (w i).b - p.B w ^ 2) =
      2 * p.B w * p.B w - 1 * p.B w ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,p.sum_len,unit_len]
    simp_rw [mul_left_comm (Cell.len _) (2 * p.B w)]
    rw [← Finset.mul_sum]
    rfl
  rw [he] at hh
  linarith

def equal (n : ℕ) (hn : 0 < n) := Tiles.uniform unit n hn

theorem length_equal (hn : 0 < n) (i : Fin n) : ((equal n hn).cell i).len = 1/(n:ℝ) := by
  rw [equal,Tiles.uniform_len,unit_len]

theorem equal_mesh (hn : 0 < n) : (equal n hn).Mesh (1/(n:ℝ)) :=
  fun i => (length_equal hn i).le

def Normal (w : ι → Mix) : Prop :=
  (∑ i, (w i).buy.p) = 1 ∧ (∑ i, (w i).sell.p) = 1

theorem normal_B (hn : 0 < n) {w : Fin n → Mix} (hw : Normal w) :
    (equal n hn).B w = 2/(n:ℝ) := by
  simp only [Tiles.B,length_equal,← Finset.mul_sum,Mix.b,Finset.sum_add_distrib,hw.1,hw.2]
  ring

theorem normal_scale (hn : 0 < n) {w : Fin n → Mix} (hw : Normal w) (k : ℝ) :
    k * (4 * (1/(n:ℝ)^3)) ≤
      1/(n:ℝ) * (k^2 * (equal n hn).A w + (equal n hn).B w) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have ha := (equal n hn).variance w
  rw [normal_B hn hw] at ha ⊢
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left ha (sq_nonneg k)) _) (by positivity))
  field_simp
  nlinarith [sq_nonneg (2*k-1)]

theorem balance_equal (hn : 0 < n) (w : Fin n → Mix) :
    (equal n hn).Balanced w ↔ (∑ i, (w i).buy.p) = ∑ i, (w i).sell.p := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Tiles.Balanced,length_equal,← Finset.mul_sum,Mix.x,Finset.sum_sub_distrib]
  rw [mul_eq_zero,or_iff_right (by positivity), sub_eq_zero]

/-- It suffices to check all common rescalings of normalized profiles. -/
theorem normalized_upper (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    (H : ∀ w, Normal w → ∀ k : ℝ, 0 ≤ k →
      0 ≤ k * (equal n hn).J w + s * (k^2 * (equal n hn).A w + (equal n hn).B w)) :
    Safe (s + F (2*(1/(n:ℝ)))) := by
  apply Tiles.upper _ (equal_mesh hn) hs
  intro w hw
  let p := equal n hn
  let V := ∑ i, (w i).buy.p
  have he : V = ∑ i, (w i).sell.p := (balance_equal hn w).1 hw
  have hv : 0 ≤ V := Finset.sum_nonneg fun i _ => (w i).buy.pn
  rcases hv.eq_or_lt with hz|hp
  · have hb : p.B w = 0 := by
      simp only [p,Tiles.B,length_equal,← Finset.mul_sum,Mix.b,Finset.sum_add_distrib]
      rw [← he,show ∑ i, (w i).buy.p = 0 from hz.symm,← hz,add_zero,mul_zero]
    exact (by
      change 0 ≤ p.J w + s * p.D w
      rw [p.J_zero w (Or.inr hb),zero_add]
      exact mul_nonneg hs (p.D_nn w))
  let k := Real.sqrt V
  have hk : 0 < k := Real.sqrt_pos.2 hp
  have hk2 : k^2 = V := Real.sq_sqrt hv
  let u := fun i => (w i).mul k⁻¹ (inv_nonneg.mpr hk.le)
  have hp1 : ∀ i, (u i).buy.p = k⁻¹^2 * (w i).buy.p := by
    intro i
    simp only [u,Mix.mul,Side.p,Side.mul]
    ring
  have hp2 : ∀ i, (u i).sell.p = k⁻¹^2 * (w i).sell.p := by
    intro i
    simp only [u,Mix.mul,Side.p,Side.mul]
    ring
  have hh : Normal u := by
    have h : k⁻¹ ^ 2 * V = 1 := by rw [← hk2, inv_pow,inv_mul_cancel₀ (by positivity)]
    constructor
    · simp only [hp1,← Finset.mul_sum]
      exact h
    · simp only [hp2,← Finset.mul_sum, ← he,h]
  have ht := H u hh k hk.le
  unfold u at ht
  rw [Tiles.J_mul,Tiles.A_mul,Tiles.B_mul] at ht
  rw [Tiles.D_eq]
  have hf : k * (k⁻¹^3 * p.J w) + s * (k^2 * (k⁻¹^4 * p.A w) + k⁻¹^2 * p.B w) =
      (k⁻¹)^2 * (p.J w + s * (p.A w + p.B w)) := by field_simp
  rw [hf] at ht
  exact nonneg_of_mul_nonneg_right ht (by positivity)

end Impact
