import Impact.Kernel
/-! Uniform polynomial approximation on a relative half-interval.
The error estimate uses a first order differential equation. -/
noncomputable section
open Set
namespace Impact.Fast

namespace Taylor

def coeff : ℕ → ℝ
  | 0 => 1
  | m+1 => ((m:ℝ)-7/4) * coeff m / (m+1)

theorem next (m : ℕ) : ((m:ℝ)+1)*coeff (m+1) = ((m:ℝ)-7/4) * coeff m := by
  rw [coeff, mul_div_cancel₀ _ (by positivity)]

theorem size (m : ℕ) : |coeff m| ≤ 2 := by
  induction m with
  | zero => norm_num [coeff]
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      norm_num [coeff]
    have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h0 : (0:ℝ) < m+1 := by positivity
    rw [coeff,abs_div,abs_mul,abs_of_pos h0,div_le_iff₀ h0,mul_comm (2:ℝ)]
    exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) ih (abs_nonneg _) h0.le

def poly (m : ℕ) (t : ℝ) := ∑ i ∈ Finset.range (m+1), coeff i * t^i

theorem succ (m : ℕ) (t : ℝ) :
    poly (m+1) t = poly m t + coeff (m+1) * t^(m+1) := by
  rw [poly,poly,Finset.sum_range_succ]

theorem zero (m : ℕ) : poly m 0 = 1 := by
  induction m with
  | zero => norm_num [poly,coeff]
  | succ m ih => simp [succ,ih]

theorem ode (m : ℕ) (t : ℝ) :
    ∃ r, HasDerivAt (poly m) r t ∧
      (1-t)*r + 7/4 * poly m t = (7/4 - m)*coeff m*t^m := by
  induction m with
  | zero =>
    refine ⟨0,?_,by simp [poly,coeff]⟩
    rw [show poly 0 = fun _ => (1:ℝ) by ext; simp [poly,coeff]]
    exact hasDerivAt_const t _
  | succ m ih =>
    obtain ⟨r,hr,he⟩ := ih
    have hh := hr.add ((hasDerivAt_pow (m+1) t).const_mul (coeff (m+1)))
    refine ⟨r + coeff (m+1) * (↑(m+1) * t^(m+1-1)), ?_, ?_⟩
    · rw [show poly (m+1) = poly m + (fun x : ℝ => coeff (m+1)*x^(m+1)) from funext (succ m)]
      exact hh
    rw [succ,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    linear_combination he + t^m * next m

def barrier (m : ℕ) (a x : ℝ) :=
  (a * poly m x + 8 * x^(m+1)) * (1-x)^(-(7/4):ℝ)

theorem barrier_inc (m : ℕ) {a : ℝ} (ha : |a| ≤ 1) :
    MonotoneOn (barrier m a) (Icc 0 (1/2)) := by
  have HD (x : ℝ) (hx : x ∈ Icc 0 (1/2:ℝ)) :
      ∃ d, HasDerivAt (barrier m a) d x ∧ 0 ≤ d := by
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    obtain ⟨r,hr,he⟩ := ode m x
    have hh := ((hr.const_mul a).add ((hasDerivAt_pow (m+1) x).const_mul 8)).mul
      (((hasDerivAt_id' x).const_sub 1).rpow_const (p:=-(7/4)) (Or.inl hx1.ne'))
    have hc : |a*((7/4-m)*coeff m)| ≤ 4*((m:ℝ)+1) := by
      have hm : 0 ≤ (m:ℝ) := by positivity
      rw [abs_mul,abs_mul]
      have h1 : |(7/4:ℝ)-m| ≤ 2*((m:ℝ)+1) :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_of_le_one_left (by positivity) ha).trans
        ((mul_le_mul h1 (size m) (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have h2 : 0 ≤ a*((7/4-m)*coeff m)+8*((m:ℝ)+1)*(1-x)+14*x := by
      linarith only [hx.1,(abs_le.mp hc).1,
        mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ (m:ℝ)+1 by positivity)]
    let d := (a*((7/4-m)*coeff m)+8*((m:ℝ)+1)*(1-x)+14*x) *
      x^m * (1-x)^(-(7/4)-1:ℝ)
    refine ⟨d,hh.congr_deriv ?_,mul_nonneg (mul_nonneg h2 (pow_nonneg hx.1 _))
      (Real.rpow_nonneg hx1.le _)⟩
    simp only [Pi.add_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have hw : (1-x)^(-(7/4):ℝ) = (1-x)^(-(7/4)-1:ℝ)*(1-x) := by
      rw [Real.rpow_sub_one hx1.ne',div_mul_cancel₀ _ hx1.ne']
    rw [hw, pow_succ]
    unfold d
    linear_combination a*(1-x)^(-(7/4)-1:ℝ) * he
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (HD t ht).choose_spec.1.continuousAt.continuousWithinAt)
    (fun t ht => (HD t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      obtain ⟨d,hd,hn⟩ := HD t (interior_subset ht)
      rwa [hd.deriv])

theorem compare (m : ℕ) {x a : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) (ha : |a| ≤ 1) :
    a*(1-x)^(7/4:ℝ) ≤ a*poly m x + 8*x^(m+1) := by
  have h := barrier_inc m ha (show 0 ∈ Icc 0 (1/2:ℝ) by norm_num) hx hx.1
  have hp : 0 < 1-x := by linarith [hx.2]
  simp only [barrier,zero,zero_pow (Nat.succ_ne_zero _),Real.one_rpow,mul_zero,
    add_zero,mul_one,sub_zero] at h
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv] at h
  exact (le_div_iff₀ (by positivity)).mp h

theorem error (m : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (1/2:ℝ)) :
    |(1-x)^(7/4:ℝ) - poly m x| ≤ 8/2^m := by
  have hp := pow_le_pow_left₀ hx.1 hx.2 (m+1)
  rw [div_pow,one_pow,pow_succ (2:ℝ)] at hp
  have h : 8 * x^(m+1) ≤ 8 / 2^m := by
    refine (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    field_simp
    norm_num
  exact abs_le.mpr ⟨by linarith only [h,compare m hx (a:=-1) (by norm_num)],
    by linarith only [h,compare m hx (a:=1) (by norm_num)]⟩

end Taylor
end Impact.Fast
