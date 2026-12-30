import Impact.Form
import Impact.Minorant
/-!
Uniform bound for replacing both factors by their separate cell means.
This estimate has no modulus-of-continuity or supremum-norm hypothesis.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


variable {ι : Type} [Fintype ι] {h : ℝ} {x y : ℝ → ℝ}

theorem Cell.bound_weight (c : Cell) (hx : Continuous x) (hy : Continuous y)
    (hx0 : ∀ t, 0 ≤ x t) (L E : ℝ) (hle : ∀ t ∈ c.dom, y t - L ≤ E) :
    c.mass (fun t => x t * y t) - L * c.mass x ≤ E * c.mass x := by
  rw [← c.mass_mul, ← c.mass_mul, ← c.mass_sub (hx.mul hy) (continuous_const.mul hx)]
  exact c.mass_mono (by fun_prop) (by fun_prop) fun t ht => by
    linarith [mul_le_mul_of_nonneg_left (hle t ht) (hx0 t)]

namespace Tiles

variable (p : Grid ι)

theorem sum_res_row (hp : p.Mesh h) (i : ι) (hx : Continuous x) (hx0 : ∀ t, 0 ≤ x t) :
    ∑ j, res (p.cell i) (p.cell j) (low (p.cell i) (p.cell j)) x (fun _ => 1) ≤
       F (2*h) * (p.cell i).mass x := by
  simp only [res,Finset.sum_sub_distrib,Cell.mass_const,mul_one]
  rw [p.sum_form_right _ hx continuous_const, form_eq _ _ hx continuous_const]
  simp only [mul_one]
  simp_rw [mul_right_comm (low _ _) ((p.cell i).mass x)]
  rw [← Finset.sum_mul]
  exact (p.cell i).bound_weight hx (by simp only [row]; fun_prop)
    hx0 _ _ fun _ ht => p.row_bound hp i ht

theorem sum_res_col (hp : p.Mesh h) (j : ι) (hy : Continuous y) (hy0 : ∀ t, 0 ≤ y t) :
    ∑ i, res (p.cell i) (p.cell j) (low (p.cell i) (p.cell j)) (fun _ => 1) y ≤
       F (2*h) * (p.cell j).mass y := by
  simp only [res,Finset.sum_sub_distrib,Cell.mass_const,mul_one]
  rw [p.sum_form_left _ continuous_const hy, form_swap _ _ continuous_const hy]
  simp only [mul_one]
  rw [← Finset.sum_mul]
  exact (p.cell j).bound_weight hy (by simp only [col]; fun_prop)
    hy0 _ _ fun _ hu => p.col_bound hp j hu

theorem residual (hp : p.Mesh h) (X Y : ι → ℝ → ℝ)
    (hx : ∀ i, Continuous (X i)) (hy : ∀ i, Continuous (Y i)) :
    2 * |∑ i, ∑ j, res (p.cell i) (p.cell j) (low (p.cell i) (p.cell j)) (X i) (Y j)| ≤
      F (2*h) * ((∑ i, (p.cell i).mass (fun t => X i t ^ 2)) +
        ∑ j, (p.cell j).mass (fun t => Y j t ^ 2)) := by
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  simp only [Finset.mul_sum]
  let L := fun i j => res (p.cell i) (p.cell j) (low (p.cell i) (p.cell j))
    (fun t => X i t ^ 2) (fun _ => 1)
  let R := fun i j => res (p.cell i) (p.cell j) (low (p.cell i) (p.cell j))
    (fun _ => 1) (fun t => Y j t ^ 2)
  refine le_trans (b:= ∑ i, ∑ j, (L i j + R i j)) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => res_abs _ _ _ (low_le _ _) (hx i) (hy j)
  · simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    apply add_le_add
    · exact Finset.sum_le_sum fun i _ =>
        p.sum_res_row hp i ((hx i).pow 2) (fun _ => sq_nonneg _)
    · rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        p.sum_res_col hp j ((hy j).pow 2) (fun _ => sq_nonneg _)

/-- Impact of two independently averaged fields. -/
def mat (X Y : ι → ℝ) := ∑ i, ∑ j, W (p.cell i) (p.cell j) * X i * Y j
def small (x y : ℝ → ℝ) := ∑ i, ∑ j,
    low (p.cell i) (p.cell j) * (p.cell i).mass x * (p.cell j).mass y

theorem err_form (hp : p.Mesh h) (hx : Continuous x) (hy : Continuous y) :
    2 * |form unit unit x y - p.small x y| ≤
      F (2*h) * (unit.mass (fun t => x t ^ 2) + unit.mass (fun t => y t ^ 2)) := by
  have hh := p.residual hp (fun _ => x) (fun _ => y) (fun _ => hx) (fun _ => hy)
  simp only [res, Finset.sum_sub_distrib, p.sum_form_right _ hx hy, p.sum_form_left _ hx hy,
    p.sum_mass _ (unit.intg (hx.pow 2)), p.sum_mass _ (unit.intg (hy.pow 2))] at hh
  exact hh

theorem err_mat (hp : p.Mesh h)
    (X Y : ι → ℝ) (hX : ∀ i, (p.cell i).mass x = (p.cell i).len * X i)
    (hY : ∀ i, (p.cell i).mass y = (p.cell i).len * Y i) :
    2 * |p.mat X Y - p.small x y| ≤
      F (2*h) * ((∑ i, (p.cell i).len * X i ^ 2) + ∑ i, (p.cell i).len * Y i ^ 2) := by
  have hh := p.residual hp (fun i _ => X i) (fun i _ => Y i)
    (fun _ => continuous_const) (fun _ => continuous_const)
  simp only [res, Finset.sum_sub_distrib, form_const, Cell.mass_const] at hh
  simp only [small,mat,hX,hY]
  exact hh

end Tiles

theorem Cell.mean_sq (c : Cell) (hx : Continuous x) {X : ℝ} (he : c.mass x = c.len * X) :
    c.len * X ^ 2 ≤ c.mass (fun t => x t ^ 2) := by
  have hh := c.mass_mono (f:= fun t => 2 * X * x t - X ^ 2)
    (g:=fun t => x t ^ 2) (by fun_prop) (by fun_prop) (fun t _ => by nlinarith [sq_nonneg (x t-X)])
  rw [c.mass_sub (continuous_const.mul hx) continuous_const, c.mass_mul, c.mass_const, he] at hh
  linarith

theorem Tiles.means (p : Grid ι) (hx : Continuous x)
    (X : ι → ℝ) (hX : ∀ i, (p.cell i).mass x = (p.cell i).len * X i) :
    ∑ i, (p.cell i).len * X i ^ 2 ≤ unit.mass (fun t => x t ^ 2) := by
  rw [← p.sum_mass _ (unit.intg (hx.pow 2))]
  exact Finset.sum_le_sum fun i _ => (p.cell i).mean_sq hx (hX i)

theorem Tiles.error (p : Grid ι) (hp : p.Mesh h) (hx : Continuous x) (hy : Continuous y)
    (X Y : ι → ℝ) (hX : ∀ i, (p.cell i).mass x = (p.cell i).len * X i)
    (hY : ∀ i, (p.cell i).mass y = (p.cell i).len * Y i) :
    |form unit unit x y - p.mat X Y| ≤
    F (2*h) * (unit.mass (fun t => x t ^ 2) + unit.mass (fun t => y t ^ 2)) := by
  have A := p.err_form hp hx hy
  have B := (p.err_mat hp X Y hX hY).trans (mul_le_mul_of_nonneg_left
    (add_le_add (p.means hx X hX) (p.means hy Y hY)) (F_nn _))
  have hh := abs_sub_le (form unit unit x y) (p.small x y) (p.mat X Y)
  rw [abs_sub_comm (p.small x y)] at hh
  linarith

end Impact
