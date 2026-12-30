import Impact.Weave.Resolution
/-! A seventh-quarter upper rate for both real and discretized tables. -/
noncomputable section
namespace Impact.Weave
open Ritter Mesh Phase Relax
variable {n : ℕ} {h : ℝ}

theorem width_power (hn : Step n h) :
    h*rad h = 1/(n:ℝ)^(7/4:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn.nat
  rw [rad_eq hn.pos.le]
  calc
    _ = h^(7/4:ℝ) := by
      rw [show (7/4:ℝ) = 1+3/4 by norm_num,Real.rpow_add hn.pos,Real.rpow_one]
    _ = _ := by rw [←hn.width,Real.div_rpow (by norm_num) hp.le,Real.one_rpow]

theorem real_bound (hn : Step n h) :
    threshold-grid_threshold n hn.nat ≤ 4*10^33*(h*rad h) := by
  obtain ⟨m,hm⟩ := exists_best
  obtain ⟨w,hw,ha,hb,hj⟩ := hm.compress (equal n hn.nat)
  have hs := (grid_cutoff hn.nat _).2 le_rfl
  have ht := hs.2 w hw
  rw [Tiles.D_eq,hj,hb] at ht
  have hd : 1/2000 ≤ A m+B m := by linarith only [hm.size,hm.norm]
  have he := (accuracy hm hn).2
  rw [err,hm.profile.exact hn] at he
  apply le_of_mul_le_mul_right _ (by linarith only [hd] : 0 < A m+B m)
  linarith only [ht,hm.zero,he,mul_le_mul_of_nonneg_right hd (mul_nonneg hn.pos.le (rad_nn h)),
    mul_le_mul_of_nonneg_left ha hs.1]

theorem table_bound (hn : Step n h) :
    threshold-Net.sample n hn.nat ≤ 5*10^33*(h*rad h) := by
  have he := rounding hn.nat
  rw [hn.width] at he
  linarith only [he,real_bound hn,mul_le_mul_of_nonneg_left (rad_small hn.pos.le hn.le) hn.pos.le,
    sq_nonneg h]

theorem grid_rates (hn : 0 < n) :
    Floor.tiny^3/(2*(n:ℝ)^2) ≤ threshold - grid_threshold n hn ∧
    threshold - grid_threshold n hn ≤ 4*10^33/(n:ℝ)^(7/4:ℝ) := by
  refine ⟨Floor.all_grids hn,?_⟩
  have he := real_bound (Step.of_nat hn)
  rwa [width_power (Step.of_nat hn),←mul_div_assoc,mul_one] at he

theorem table_rates (hn : 0 < n) :
    Floor.tiny^3/(2*(n:ℝ)^2) ≤ threshold - Net.sample n hn ∧
    threshold - Net.sample n hn ≤ 5*10^33/(n:ℝ)^(7/4:ℝ) := by
  refine ⟨(Floor.all_grids hn).trans (sub_le_sub_left (Floor.code_le hn _) _),?_⟩
  have he := table_bound (Step.of_nat hn)
  rwa [width_power (Step.of_nat hn),←mul_div_assoc,mul_one] at he

end Impact.Weave
