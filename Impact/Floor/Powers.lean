import Impact.Mesh.Grid
noncomputable section
open Set MeasureTheory
namespace Impact.Floor
open Phase Mesh
variable {x y h : ℝ}

theorem rad_as (hx : 0 ≤ x) : rad x = x * G x := by
  rcases hx.eq_or_lt with e|e
  · subst x; simp
  rw [rad_eq hx,G,posPow_of_nonneg _ hx]
  conv_rhs => lhs; rw [← Real.rpow_one x]
  rw [← Real.rpow_add e]
  norm_num

theorem G_sq (hx : 0 < x) : G x ^ 2 = (Real.sqrt x)⁻¹ := by
  rw [G,posPow_of_nonneg _ hx.le,← Real.rpow_mul_natCast hx.le,
      Real.sqrt_eq_rpow,← Real.rpow_neg hx.le]
  norm_num

theorem G_scale (hx : 0 < x) (hy : 0 < y) : G (x*y) = G x * G y := by
  unfold G
  rw [posPow_of_nonneg _ (mul_pos hx hy).le,posPow_of_nonneg _ hx.le,
    posPow_of_nonneg _ hy.le,Real.mul_rpow hx.le hy.le]

theorem G2 : G 2 = ρ := by
  have he := rad_as (show (0:ℝ) ≤ 2 by norm_num)
  rw [ρ,he]
  ring

theorem G3 : 1 ≤ 2*G 3 := by
  have h1 := G_anti (x:=3) (y:=2*2) (by norm_num) (by norm_num)
  rw [G_scale (by norm_num) (by norm_num),G2] at h1
  nlinarith [rho_bounds.1]

theorem rad_root (hx : 0 ≤ x) : rad x ^ 2 = x*Real.sqrt x := by
  rcases hx.eq_or_lt with e|e
  · subst x;simp
  rw [rad_as hx, mul_pow,G_sq e]
  have h := Real.sq_sqrt hx
  have := Real.sqrt_pos.2 e
  field_simp
  nlinarith

theorem rad_key (hh : 0 < h) (hx : 0 < x) :
    rad h * G x = h * G (x*h) := by
  rw [G_scale hx hh,rad_as hh.le]
  ring

theorem quarter_bound (hx : 0 < x) (hy : 1 ≤ y) : G (x*y) ≤ G x :=
  G_anti hx (le_mul_of_one_le_right hx.le hy)

theorem G_pos (hx : 0 < x) : 0 < G x := by
  rw [G,posPow_of_nonneg _ hx.le];positivity

theorem G_one : G 1 = 1 := by norm_num [G,posPow]

theorem G_ceil {m : ℕ} (hm : 0 < m) :
    G m ≤ 2 * G (m+1) := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have e := G_anti (x:=(m:ℝ)+1) (y:=2*m) (by positivity) (by linarith)
  rw [G_scale (by norm_num) (by linarith),G2] at e
  nlinarith [rho_bounds.1, G_nn m]

end Impact.Floor
