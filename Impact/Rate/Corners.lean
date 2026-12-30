import Impact.Moving.Norm
/-! Adjacent windows give an ordered tent. Its weighted integral
represents the causal kernel itself, including the zero half-line. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def coeff : ℝ := 2*((2:ℝ)^(1/4:ℝ)-1)
theorem coeff_pos : 0 < coeff := by
  have h : 1 < (2:ℝ)^(1/4:ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  unfold coeff
  linarith

theorem ordered_tent {d r : ℝ} (hd : 0 < d) :
    tent |d-r| r = 2*tent (d/2) r - 2*tent d r := by
  unfold tent
  rw [abs_eq_max_neg]
  all_goals
    rcases le_total r (d/2) with h|h
    · rw [max_eq_left (show -(d-r) ≤ d-r by linarith),max_eq_right (by linarith),
        max_eq_right (by linarith),max_eq_right (by linarith)]
      ring
    rcases le_total r d with k|k
    · rw [max_eq_left (show -(d-r) ≤ d-r by linarith),max_eq_left (by linarith),
        max_eq_left (by linarith),max_eq_right (by linarith)]
      ring
    rw [max_eq_right (show d-r ≤ -(d-r) by linarith),max_eq_left (by linarith),
        max_eq_left (by linarith),max_eq_left (by linarith)]
    ring

theorem ordered_scale {d : ℝ} (hd : 0 < d) :
    G (d/2) = 2^(1/4:ℝ) * G d := by
  unfold G
  rw [posPow_of_nonneg _ hd.le,posPow_of_nonneg _ (by positivity),
    Real.div_rpow hd.le (by norm_num),show (-1/4:ℝ) = -(1/4) by ring,
    Real.rpow_neg (show (0:ℝ) ≤ 2 by norm_num),div_inv_eq_mul,mul_comm]

theorem ordered_weight (d : ℝ) :
    Integrable (fun r => weight r * tent |d-r| r) posReal ∧
    (∫ r, weight r * tent |d-r| r ∂posReal) = (16/5)*coeff*G d := by
  rcases le_or_gt d 0 with hd|hd
  · have he : (fun r => weight r * tent |d-r| r) = fun _ => 0 := by
      ext r
      have ha := neg_le_abs (d-r)
      rw [tent,max_eq_right (by linarith),mul_zero]
    rw [he,integral_zero,G_zero hd,mul_zero]
    exact ⟨integrable_zero _ _ _,rfl⟩
  have he : (fun r => weight r * tent |d-r| r) =
      fun r => 2*(weight r * tent (d/2) r) - 2*(weight r * tent d r) := by
    ext r
    rw [ordered_tent hd]
    ring
  have hh : 0 < d/2 := by positivity
  have h1 := (weighted hh).1.const_mul 2
  have h2 := (weighted hd).1.const_mul 2
  rw [he]
  refine ⟨h1.sub h2,?_⟩
  rw [integral_sub h1 h2,integral_const_mul,integral_const_mul,
    (weighted hh).2,(weighted hd).2,ordered_scale hd,coeff]
  ring

end Impact.Rate
