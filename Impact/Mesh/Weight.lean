import Impact.Mesh.Local
/-! Unit block weights. The causal singularity on the diagonal is included. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Mesh
open Phase
variable {i j : ℤ} {x y h : ℝ}

def ρ := rad 2 / 2

theorem rad_mul (a b : ℝ) : rad (a*b) = rad a * rad b := by
  unfold rad
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem rad_four (hh : 0 ≤ h) : rad h ^ 4 = h ^ 3 := by
  rw [rad_eq hh, ← Real.rpow_mul_natCast hh,show (3/4:ℝ)*(4:ℕ) = (↑(3:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

theorem rho_bounds : 4/5 ≤ ρ ∧ ρ ≤ 6/7 := by
  have h : ρ^4 = 1/2 := by
    rw [ρ,div_pow,rad_four (by norm_num)]
    norm_num
  have h0 := div_nonneg (rad_nn 2) (show (0:ℝ) ≤ 2 by norm_num)
  constructor
  · by_contra! ha
    have hu := pow_le_pow_left₀ h0 ha.le 4
    change ρ ^ 4 ≤ (4/5:ℝ)^4 at hu
    linarith
  · by_contra! ha
    linarith only [h,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6/7) ha.le 4]

theorem P_scale (hh : 0 ≤ h) (x : ℝ) : P (h*x) = h * rad h * P x := by
  have he : 0 ≤ max x 0 := le_max_right _ _
  rw [P,P,posPow,posPow,show max (h*x) 0 = h*max x 0 by rw [mul_max_of_nonneg _ _ hh,mul_zero],
    Real.mul_rpow hh he,show (7/4:ℝ) = 1+3/4 by norm_num, Real.rpow_add_of_nonneg hh
      (by norm_num) (by norm_num),Real.rpow_one,rad_eq hh]
  ring

theorem P_double (x : ℝ) : P (2*x) = 4*ρ*P x := by
  rw [P_scale (by norm_num),ρ]
  ring

def weight (j : ℤ) := P (j+1) + P (j-1) - 2*P j

theorem weight_zero (hj : j < 0) : weight j = 0 := by
  have h : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
  unfold weight
  rw [P_zero (by linarith),P_zero (by linarith),P_zero (by linarith)]
  ring

theorem weight_diag : weight 0 = 16/21 := by
  norm_num [weight,P,posPow]

theorem weight_one : weight 1 = (4*ρ-2)*(16/21) := by
  have h := P_double 1
  rw [mul_one] at h
  norm_num [weight,h,show P 1 = 16/21 by norm_num [P,posPow],P_zero le_rfl]
  ring

theorem weight_split (j : ℤ) :
    weight (2*j-1)+2*weight (2*j)+weight (2*j+1) = 4*ρ*weight j := by
  unfold weight
  push_cast
  rw [show 2*(j:ℝ)-1-1=2*(j-1) by ring,show 2*(j:ℝ)+1+1=2*(j+1) by ring,
    sub_add_cancel, add_sub_cancel_right]
  rw [P_double,P_double,P_double]
  ring

def rowFee (j : ℤ) (t : ℝ) := unit.mass fun u => G (t+j-u)

theorem rowFee_cont (j : ℤ) : Continuous (rowFee j) := by
  unfold rowFee
  simp only [row]
  fun_prop

theorem weight_int (j : ℤ) : weight j = unit.mass (rowFee j) := by
  let d : Cell := ⟨-j,1-j,by linarith⟩
  have he : W unit d = weight j := by
    simp only [W,unit,d,weight]
    ring_nf
  rw [←he,W_row]
  apply unit.mass_congr
  intro t _
  simp only [d,rowFee,row,unit]
  ring_nf

theorem weight_nn (j : ℤ) : 0 ≤ weight j := by
  rw [weight_int]
  exact unit.mass_nn (fun _ _ => unit.mass_nn fun _ _ => G_nn _)

theorem weight_anti (hi : 1 ≤ i) (h : i ≤ j) : weight j ≤ weight i := by
  rw [weight_int,weight_int]
  apply unit.mass_mono (rowFee_cont _) (rowFee_cont _)
  intro t ht
  apply setIntegral_mono_on (G_intL _ _) (G_intL _ _) unit.meas
  intro u hu
  apply G_anti
  · have h1 : (1:ℝ) ≤ i := by exact_mod_cast hi
    change 0 < t ∧ t ≤ 1 at ht
    change 0 < u ∧ u ≤ 1 at hu
    linarith
  · gcongr

theorem weight_le (j : ℤ) : weight j ≤ 2 := by
  rcases lt_trichotomy j 0 with h|h|h
  · rw [weight_zero h];norm_num
  · rw [h,weight_diag];norm_num
  · exact (weight_anti le_rfl (show 1 ≤ j by omega)).trans (by rw [weight_one];linarith [rho_bounds.2])

end Impact.Mesh
