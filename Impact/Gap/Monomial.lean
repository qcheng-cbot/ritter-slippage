import Impact.Gap.Convergence
/-!
Exact formulas for the regularized derivative of a polynomial in
the limit. A real recurrence avoids evaluating further beta integrals.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def coeff : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k:ℝ)+1)/(k+1/4)*coeff k

def betaMoment (t : ℝ) (k : ℕ) := ∫ u in (0:ℝ)..t, ell (t-u) * u^k

theorem ell_ref (t : ℝ) : IntervalIntegrable (fun u => ell (t-u)) volume 0 t := by
  have hi : IntervalIntegrable ell volume t 0 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa using hi.comp_sub_left t

theorem moment_int (t : ℝ) (k : ℕ) :
    IntervalIntegrable (fun u => ell (t-u)*u^k) volume 0 t :=
  (ell_ref t).mul_continuousOn (by fun_prop)

theorem moment_rec {t : ℝ} (ht : 0 < t) (k : ℕ) :
    betaMoment t (k+1) = 4 * ((k:ℝ)+1) * (t * betaMoment t k - betaMoment t (k+1)) := by
  let f := fun u : ℝ => -4*(t-u)^(1/4:ℝ)
  have hf : ContinuousOn f (uIcc 0 t) := by
    unfold f
    exact (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr (by norm_num)))).continuousOn
  have hd : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt f (ell (t-u)) u := by
    rw [min_eq_left ht.le,max_eq_right ht.le]
    intro u hu
    have he := ((((hasDerivAt_id' u).const_sub t).rpow_const (p:=1/4)
      (Or.inl (sub_pos.mpr hu.2).ne')).const_mul (-4))
    convert he using 1
    dsimp only [ell]
    rw [show (1:ℝ)/4-1= -3/4 by norm_num]
    ring
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hf
    (v:=fun u => u^(k+1)) (v':=fun u => ((k:ℝ)+1)*u^k) (by fun_prop)
    hd (by intro u _; simpa using hasDerivAt_pow (k+1) u) (ell_ref t)
    ((show Continuous (fun u : ℝ => ((k:ℝ)+1)*u^k) by fun_prop).intervalIntegrable _ _)
  have hz : f t = 0 := by simp [f,Real.zero_rpow]
  simp only [hz,zero_mul,zero_pow (show k+1 ≠ 0 by omega),mul_zero,sub_zero] at he
  unfold betaMoment
  rw [←intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((moment_int t k).const_mul _) (moment_int t (k+1)),
    ← intervalIntegral.integral_const_mul]
  refine (show _ = - (∫ u in (0:ℝ)..t, f u * (((k:ℝ)+1)*u^k)) by linarith only [he]).trans ?_
  rw [←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.le] at hu
  have hr : (t-u)^(1/4:ℝ) = ell (t-u)*(t-u) := by
    rcases sub_nonneg.mpr hu.2 |>.eq_or_lt with h|h
    · rw [←h,Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0),mul_zero]
    · rw [show (1:ℝ)/4 = -3/4+1 by norm_num,Real.rpow_add_one h.ne'];rfl
  dsimp only [f]
  rw [hr,pow_succ]
  ring

theorem moment_formula {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ((k:ℝ)+1) * betaMoment t k = ell t * (coeff (k+1)*t^(k+1)) := by
  induction k with
  | zero =>
    simp only [betaMoment,pow_zero,mul_one,ell]
    rw [intervalIntegral.integral_comp_sub_left (f:=fun u : ℝ => u^(-3/4:ℝ)),sub_self,sub_zero,
      integral_rpow (Or.inl (by norm_num)),Real.zero_rpow (by norm_num),
      Real.rpow_add_one ht.ne',coeff,coeff]
    push_cast
    ring
  | succ k ih =>
    have he := moment_rec ht k
    rw [coeff,pow_succ _ (k+1)]
    push_cast
    field_simp
    linear_combination he + 4*t*ih

theorem weak_monomial (k : ℕ) :
    Weak (fun t => t^k) (fun t => ell t * (coeff k * t^k)) := by
  cases k with
  | zero => simpa only [pow_zero,coeff,one_mul,mul_one] using weak_one
  | succ k =>
    apply Weak.of_controlled (by fun_prop) (Strict.mul_on _ ell_int (by fun_prop))
    intro t ht
    change t ∈ Ioc (0:ℝ) 1 at ht
    let g := fun u : ℝ => ((k:ℝ)+1)*u^k
    have hg : IntervalIntegrable g volume 0 t := (by unfold g;fun_prop : Continuous g).intervalIntegrable _ _
    have hh (n : ℕ) : D (step n) (fun t => t^(k+1)) t =
        ∫ u in (0:ℝ)..t, ell (step n+(t-u))*g u := by
      rw [D_eq (step_pos n) ht.1.le ht.2 (by fun_prop),
        integration (step_pos n) ht.1.le (f:=fun u => u^(k+1)) (by fun_prop) hg
          (fun u _ => by simpa [g] using hasDerivAt_pow (k+1) u),
        zero_pow (show k+1 ≠ 0 by omega),mul_zero,zero_add]
    have hi : IntervalIntegrable (fun u => ell (t-u)*g u) volume 0 t := by
      unfold g
      simp only [mul_left_comm (ell _) ((k:ℝ)+1)]
      exact (moment_int t k).const_mul _
    have hs := smooth_limit ht.1.le hg
      (fun u hu => mul_nonneg (by positivity) (pow_nonneg hu.1 _)) hi
    have eq : (∫ u in (0:ℝ)..t, ell (t-u)*g u) = ell t*(coeff (k+1)*t^(k+1)) := by
      unfold g
      simp only [mul_left_comm (ell _) ((k:ℝ)+1),intervalIntegral.integral_const_mul]
      exact moment_formula ht.1 k
    simp only [hh]
    rwa [eq] at hs

end Impact.Gap
