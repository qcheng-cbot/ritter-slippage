import Impact.Weave.Prices
import Impact.Floor.Maxima
/-! Keep the small absolute-volume factor when perturbing normalized tables. -/
noncomputable section
namespace Impact.Weave
open Ritter Mesh Phase Finset
variable {ι : Type} [Fintype ι] {n M : ℕ} {p : Grid ι} {w u : ι → Mix} {δ : ℝ}

theorem row_price (p : Grid ι) (i : ι) : W (p.cell i) unit ≤ (p.cell i).len*(4/3) := by
  rw [W_row,←Cell.mass_const]
  apply Cell.mass_mono _ _ continuous_const (fun t ht => unit_row_le (p.inside i ht))
  simp_rw [row]
  fun_prop

theorem weighted_fee (hδ : 0 ≤ δ) (hz : ∀ i, |(u i).z| ≤ 1)
    (dx : ∀ i, |(u i).x-(w i).x| ≤ 2*δ^2)
    (dz : ∀ i, |(u i).z-(w i).z| ≤ 2*δ) :
    p.J u - p.J w ≤ 2*δ^2 + 8/3*δ*p.B w := by
  have he (i j : ι) : (u i).x*(u j).z - (w i).x*(w j).z ≤ 2*δ^2+(w i).b*(2*δ) := by
    have h1 : ((u i).x-(w i).x)*(u j).z ≤ 2*δ^2 := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hz j)).trans (dx i)
    have h2 : (w i).x*((u j).z-(w j).z) ≤ (w i).b*(2*δ) := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (w i).x_abs (dz j) (abs_nonneg _) (w i).bn
    linarith only [h1,h2]
  calc
    _ ≤ ∑ i, ∑ j, W (p.cell i) (p.cell j)*(2*δ^2+(w i).b*(2*δ)) := by
      simp only [Tiles.J,Tiles.mat,←sum_sub_distrib]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [mul_assoc,mul_assoc,←mul_sub]
      exact mul_le_mul_of_nonneg_left (he i j) (W_nn _ _)
    _ ≤ _ := by
      simp_rw [mul_add (W _ _),sum_add_distrib,←sum_mul]
      rw [total_W]
      have hu : ∑ i, W (p.cell i) unit*((w i).b*(2*δ)) ≤ 8/3*δ*p.B w := by
        rw [Tiles.B,mul_sum]
        apply sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_right (row_price p i) (mul_nonneg (w i).bn
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hδ))]
      simp_rw [p.sum_W_right]
      linarith only [hu,sq_nonneg δ]

open Net
theorem pack_control {v v' : Fin n → Side} (hv : Pool v) (hv' : Pool v')
    (hd : (3*(n:ℝ)+5)*tick M ≤ δ^2) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (i : Fin n) :
    let w := side (pack M v hv) (pack M v' hv') i
    w.p ≤ (v i).p ∧ w.e ≤ (v i).e ∧
    |w.p-(v i).p| ≤ δ^2 ∧ |w.q-(v i).q| ≤ δ ∧ w.q ≤ 1 := by
  have he := side_approx hv hv' hd h0 h1 i
  refine ⟨he.1,he.2.1,?_,he.2.2.2⟩
  rw [abs_of_nonpos (sub_nonpos.mpr he.1)]
  linarith only [(rounded_side M hv hv' i).2.2.1,hd,tick_pos M]

end Impact.Weave
