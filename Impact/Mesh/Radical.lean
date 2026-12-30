import Impact.Mesh.Align
/-! An elementary bootstrap for a nonnegative grid loss. The argument
only needs control at the left endpoint and a modulus in the grid origin. -/
noncomputable section
namespace Impact.Mesh
open Phase
variable {f : ℝ → ℝ → ℝ} {h : ℝ} {n : ℕ}

structure Loss (f : ℝ → ℝ → ℝ) : Prop where
  nn : ∀ {n h}, Step n h → ∀ a, 0 ≤ a → a < h → 0 ≤ f h a
  crude : ∀ {n h}, Step n h → f h 0 ≤ 2*scale*rad h
  shift : ∀ {n h}, Step n h → ∀ a, 0 ≤ a → a < h →
    f h 0 ≤ f h a + scale*(a/h)*rad h
  join : ∀ {n h}, Step n h → ∀ a, 0 ≤ a → a < h/2 →
    f h a + f h (a+h/2) ≤ 2*f (h/2) a + 18*scale*(rad h)^2

theorem Step.subdivide (hn : Step n h) (k : ℕ) : Step (2^k*n) (h/2^k) := by
  have ht := hn.pos
  refine ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by positivity)
    (Nat.ne_of_gt hn.nat)),by positivity,?_⟩
  push_cast
  rw [mul_assoc,← mul_div_assoc,hn.eq,mul_div_cancel₀ _ (by positivity)]

def allowance (h : ℝ) := 100*scale*(rad h)^2

theorem budget (h : ℝ) :
    2*allowance (h/2)+18*scale*(rad h)^2 ≤ allowance h := by
  have ho : rad h = rad 2 * rad (h/2) := by
    rw [←rad_mul,mul_div_cancel₀ _ (two_ne_zero (α:=ℝ))]
  have hi : 8/5 ≤ rad 2 := by have hh := rho_bounds.1;unfold ρ at hh;linarith
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 8/5) hi 2) (sq_nonneg (rad (h/2)))
  rw [←mul_pow (rad 2),←ho] at he
  unfold allowance scale
  linarith only [he,sq_nonneg (rad h)]

theorem Loss.one (hf : Loss f) (hn : Step n h) :
    f h 0-allowance h ≤ 2*(f (h/2) 0-allowance (h/2)) := by
  have ha := hf.join hn 0 le_rfl (half_pos hn.pos)
  rw [zero_add] at ha
  linarith only [ha,hf.nn hn (h/2) (half_pos hn.pos).le (half_lt_self hn.pos),budget h]

theorem Loss.line (hf : Loss f) (hn : Step n h) (k : ℕ) :
    f h 0-allowance h ≤ 2^k*(f (h/2^k) 0-allowance (h/2^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := hf.one (hn.subdivide k)
    rw [pow_succ,← div_div]
    exact ih.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hh (by positivity))

def sheet (f : ℝ → ℝ → ℝ) (h : ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range (2^k), f h ((i:ℝ)*(h/2^k))

theorem origin {k i : ℕ} (hp : 0 < h) (hi : i ∈ Finset.range (2^k)) :
    0 ≤ (i:ℝ)*(h/2^k) ∧ (i:ℝ)*(h/2^k) < h := by
  have hu : (i:ℝ) < 2^k := by exact_mod_cast Finset.mem_range.mp hi
  exact ⟨by positivity,(mul_lt_mul_of_pos_right hu (by positivity : 0 < h/2^k)).trans_eq
    (mul_div_cancel₀ _ (by positivity))⟩

end Impact.Mesh
