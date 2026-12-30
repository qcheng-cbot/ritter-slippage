import Impact.Mesh.Law
/-! The old code grid is sufficiently fine even for the stronger
projection theorem. Scale both charges together before estimating. -/
noncomputable section
namespace Impact.Mesh
open Phase
variable {n : ℕ}

theorem mesh_sq (hn : 0 < n) : meshError n ^ 2 = (1/(n:ℝ))^3 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [meshError,← pow_mul,show 2*2=(4:ℕ) by decide,rad_four (by positivity)]

theorem rounded_scale (hn : 0 < n) {w : Fin n → Mix} (hw : Normal w) (k : ℝ) :
    k * (4*(1/(n:ℝ)^3)) ≤ meshError n * (k^2*(equal n hn).A w+(equal n hn).B w) := by
  let t := 1/(n:ℝ)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 < t := by unfold t;positivity
  have hh : meshError n ^ 2 = t^3 := mesh_sq hn
  have hg := (equal n hn).variance w
  have hb : (equal n hn).B w = 2*t := by rw [normal_B hn hw];unfold t;ring
  rw [hb] at hg ⊢
  have he : 4*k*meshError n ≤ k^2*(2*t)^2+2*t := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    linarith only [sq_nonneg (2*k*t^2-meshError n),hh,pow_pos ht 3]
  rw [show (1:ℝ)/n^3 = t^3 by unfold t;ring,←hh]
  have hq : 0 ≤ meshError n := sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left he hq,mul_le_mul_of_nonneg_left hg
    (mul_nonneg hq (sq_nonneg k))]

theorem grid_normal (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s)
    (H : ∀ w, Normal w → ∀ k : ℝ, 0 ≤ k →
      0 ≤ k * (equal n hn).J w + s * (k^2 * (equal n hn).A w + (equal n hn).B w)) :
    ∀ w, (equal n hn).Balanced w → 0 ≤ (equal n hn).J w + s*(equal n hn).D w := by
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


theorem rounded_nonneg (hn : 0 < n) :
    ∀ w, (equal n hn).Balanced w → 0 ≤ (equal n hn).J w +
      (Net.sample n hn + meshError n)*(equal n hn).D w := by
  have ht : 0 ≤ Net.sample n hn := Net.table_nn _ _ _
  apply grid_normal hn (add_nonneg ht (show 0 ≤ meshError n from sq_nonneg _))
  intro w hw k hk
  have hδ : 1/(n:ℝ)^3 ≤ 1 := by
    have h0 : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_self zero_le_one (one_le_pow₀ h0)
  obtain ⟨u,hu,hA,hB,hJ⟩ := Net.approximant hn hw (Net.resolution hn) (by positivity) hδ
  have hcost := (equal n hn).price_bound u hu k hk
  have hh := rounded_scale hn hw k
  unfold Net.sample at *
  linarith only [hh,hcost,mul_le_mul_of_nonneg_left hJ hk,
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg k)) hB) ht]

theorem refined (hn : 0 < n) :
    Net.sample n hn ≤ threshold ∧
    threshold ≤ Net.sample n hn + 198000000000000001 / (n:ℝ)^(3/2:ℝ) := by
  have ht : 0 ≤ Net.sample n hn := Net.table_nn _ _ _
  have hh := grid_bound hn _ (add_nonneg ht (show 0 ≤ meshError n from sq_nonneg _)) (rounded_nonneg hn)
  rw [meshError_eq hn] at hh
  refine ⟨Net.table_le _ _ _,?_⟩
  rw [div_eq_mul_one_div (198000000000000001:ℝ)]
  linarith only [hh]

end Impact.Mesh
