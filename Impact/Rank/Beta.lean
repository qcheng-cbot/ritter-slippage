import Impact.Rank.Basis
import Impact.Adjoint

/-! Monomial computation for the adjoint of the causal impact. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Rank
open Gap Strict

def beta : ℕ → ℝ
  | 0 => 4/3
  | k+1 => 4*((k:ℝ)+1)/(4*((k:ℝ)+1)+3)*beta k

def moment (t : ℝ) (k : ℕ) := ∫ u in (0:ℝ)..t, G (t-u)*u^k

theorem G_shift (t a b : ℝ) : IntervalIntegrable (fun u => G (t-u)) volume a b :=
  by simpa using (G_ii (t-a) (t-b)).comp_sub_left t

theorem moment_int (t : ℝ) (k : ℕ) :
    IntervalIntegrable (fun u => G (t-u)*u^k) volume 0 t :=
  (G_shift _ _ _).mul_continuousOn (by fun_prop)

theorem moment_rec {t : ℝ} (ht : 0 < t) (k : ℕ) :
    moment t (k+1) = 4/3 * ((k:ℝ)+1)*(t*moment t k-moment t (k+1)) := by
  let f := fun u : ℝ => -(4/3)*(t-u)^(3/4:ℝ)
  have hf : ContinuousOn f (uIcc 0 t) := by
    unfold f
    exact (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr (by norm_num)))).continuousOn
  have hd : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt f (G (t-u)) u := by
    rw [min_eq_left ht.le,max_eq_right ht.le]
    intro u hu
    have he := ((((hasDerivAt_id' u).const_sub t).rpow_const (p:=3/4)
      (Or.inl (sub_pos.mpr hu.2).ne')).const_mul (-(4/3)))
    rw [G,posPow_of_nonneg _ (sub_nonneg.mpr hu.2.le)]
    convert he using 1
    dsimp
    rw [show (3:ℝ)/4-1= -1/4 by norm_num]
    ring
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hf
    (v:=fun u => u^(k+1)) (v':=fun u => ((k:ℝ)+1)*u^k) (by fun_prop)
    hd (by intro u _; simpa using hasDerivAt_pow (k+1) u) (G_shift t 0 t)
    ((show Continuous (fun u : ℝ => ((k:ℝ)+1)*u^k) by fun_prop).intervalIntegrable _ _)
  have hz : f t = 0 := by simp [f,Real.zero_rpow]
  simp only [hz,zero_mul,zero_pow (show k+1 ≠ 0 by omega),mul_zero,sub_zero] at he
  unfold moment
  rw [←intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((moment_int t k).const_mul _) (moment_int t (k+1)),
    ← intervalIntegral.integral_const_mul]
  refine (show _ = - (∫ u in (0:ℝ)..t, f u * (((k:ℝ)+1)*u^k)) by linarith only [he]).trans ?_
  rw [←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.le] at hu
  have hr : (t-u)^(3/4:ℝ) = G (t-u)*(t-u) := by
    rw [G,posPow_of_nonneg _ (sub_nonneg.mpr hu.2)]
    rcases sub_nonneg.mpr hu.2 |>.eq_or_lt with h|h
    · rw [←h,Real.zero_rpow (by norm_num : (3:ℝ)/4 ≠ 0),mul_zero]
    · rw [show (3:ℝ)/4 = -1/4+1 by norm_num,Real.rpow_add_one h.ne']
  dsimp only [f]
  rw [hr,pow_succ]
  ring

theorem beta_eval {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    moment t k = beta k*t^k*fourth t^3 := by
  rcases ht.eq_or_lt with rfl|ht
  · simp [moment,fourth,Real.zero_rpow]
  induction k with
  | zero =>
    simp only [moment,pow_zero,mul_one]
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,G_int,
      F_zero le_rfl,sub_zero,beta,F,posPow_of_nonneg _ ht.le,root3 ht.le]
    rfl
  | succ k ih =>
    have hh := moment_rec ht k
    rw [ih] at hh
    rw [beta,pow_succ]
    field_simp
    linarith only [hh]

theorem future_pow {t : ℝ} (ht : t ∈ unit.dom) (k : ℕ) :
    future (fun u => (1-u)^k) t = beta k*(1-t)^k*r4 t^3 := by
  have ha : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hb : 1-t ≤ 1 := sub_le_self _ (show 0 < t from ht.1).le
  rw [future,Cell.mass_eq]
  change (∫ x in (0:ℝ)..1, G (x-t)*(1-x)^k) = _
  have hx : (∫ x in (0:ℝ)..1, G (x-t)*(1-x)^k) =
      ∫ u in (0:ℝ)..1, G ((1-t)-u)*u^k := by
    have eq := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => G ((1-t)-u)*u^k) 1 (a:=0) (b:=1)
    rw [sub_self,sub_zero] at eq
    rw [←eq]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [show 1-t-(1-y)=y-t by ring]
  rw [hx,←intervalIntegral.integral_add_adjacent_intervals (moment_int (1-t) k)
    ((G_shift (1-t) (1-t) 1).mul_continuousOn (by fun_prop))]
  have hz : (∫ u in 1-t..1, G (1-t-u)*u^k) = 0 := by
    rw [intervalIntegral.integral_of_le hb]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      by rw [G_zero (sub_nonpos.mpr hu.1.le),zero_mul]
  rw [hz,add_zero]
  exact beta_eval ha k

theorem mass_pow (k : ℕ) : unit.mass (fun t => (1-t)^k) = 1/((k:ℝ)+1) := by
  rw [Cell.mass_eq]
  change (∫ x in (0:ℝ)..1, (1-x)^k) = _
  rw [intervalIntegral.integral_comp_sub_left (f:=fun t : ℝ => t^k),sub_self,sub_zero,
    integral_pow]
  simp

end Impact.Rank
