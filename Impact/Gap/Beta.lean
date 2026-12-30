import Impact.Gap.Mean
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Real.Pi.Bounds
/-!
The degree 3/4 Abel integral has inverse normalization π√2.
The value is needed only through its positivity and a rational upper bound.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def B : ℝ := Real.pi * Real.sqrt 2
theorem B_pos : 0 < B := by unfold B; positivity

theorem B_le : B ≤ 4443/1000 := by
  have hh : Real.sqrt 2 ≤ (141422:ℝ)/100000 := by
    rw [Real.sqrt_le_iff];norm_num
  unfold B
  exact (mul_le_mul Real.pi_lt_d4.le hh (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

theorem evalB :
    Complex.betaIntegral (3/4) (1/4) = (B:ℂ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=3/4) (t:=1/4)
    (by norm_num) (by norm_num)
  rw [show (3:ℂ)/4+1/4=1 by norm_num,Complex.Gamma_one,one_mul,mul_comm] at h
  have he := Complex.Gamma_mul_Gamma_one_sub (1/4)
  rw [show (1:ℂ)-1/4=3/4 by norm_num] at he
  rw [← h,he]
  have eq : Real.pi / Real.sin (Real.pi*(1/4)) = B := by
    rw [show Real.pi*(1/4) = Real.pi/4 by ring,Real.sin_pi_div_four,B]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← eq]
  push_cast
  rfl

theorem beta_scaled {r : ℝ} (hr : 0 < r) :
    (∫ x in (0:ℝ)..r, G x * ell (r-x)) = B := by
  have hh := Complex.betaIntegral_scaled (3/4) (1/4) hr
  rw [show (3:ℂ)/4+1/4-1=0 by norm_num,Complex.cpow_zero,one_mul, evalB] at hh
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,← hh]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr.le] at ht
  dsimp only [G,ell]
  rw [posPow_of_nonneg _ ht.1,Complex.ofReal_mul,Complex.ofReal_cpow ht.1,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
  push_cast
  norm_num

theorem shifted {a t : ℝ} (h : a < t) :
    (∫ u in a..t, ell (t-u) * G (u-a)) = B := by
  have he := intervalIntegral.integral_comp_sub_right (a:=a) (b:=t)
    (fun x => G x * ell (t-a-x)) a
  rw [sub_self,beta_scaled (sub_pos.mpr h)] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [show t-a-(u-a)=t-u by ring,mul_comm]

theorem shifted_int {a t : ℝ} (h : a < t) :
    IntervalIntegrable (fun u => ell (t-u)*G (u-a)) volume a t := by
  by_contra he
  exact B_pos.ne' ((shifted h).symm.trans (intervalIntegral.integral_undef he))

end Impact.Gap
