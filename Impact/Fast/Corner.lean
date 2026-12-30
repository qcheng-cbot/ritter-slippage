import Impact.Fast.Scales
/-! One endpoint pair factors into a future and a past part.
The past factor, the only one used by the program, is rational. -/
namespace Impact.Fast.Band
variable {k : ℕ}

def past (d : ℕ) (b : Basis k) : ℚ :=
  if b.1.val = level d then rel d ^ b.2.val else 0

theorem past_small (d : ℕ) (b : Basis k) : |(past d b:ℝ)| ≤ 1 := by
  unfold past
  split
  · rw [Rat.cast_pow,abs_of_nonneg (pow_nonneg (real_rel d).1 _)]
    exact pow_le_one₀ (real_rel d).1 (by linarith [(real_rel d).2])
  · norm_num

noncomputable section
def theta (x a : ℕ) : ℝ := (a:ℝ)/(x+a)
def front (k x a : ℕ) := P (((x:ℝ)+a)/N k)
def future (x : ℕ) (b : Basis k) :=
  front k x (anchor b.1) * Taylor.coeff b.2 * theta x (anchor b.1) ^ b.2.val

theorem theta_nn (x a : ℕ) : 0 ≤ theta x a := by unfold theta; positivity

theorem theta_le (x a : ℕ) : theta x a ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)

theorem front_nn (k x a : ℕ) : 0 ≤ front k x a := by
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_right _ _) _)

theorem front_le {x a : ℕ} (hx : x ≤ N k) (ha : a ≤ N k) : front k x a ≤ 9 := by
  have hn : 0 < (N k:ℝ) := by exact_mod_cast N_pos k
  have hh : ((x:ℝ)+a)/N k ≤ 3 := (div_le_iff₀ hn).2 (by
    have h1 : (x:ℝ) ≤ N k := by exact_mod_cast hx
    have h2 : (a:ℝ) ≤ N k := by exact_mod_cast ha
    linarith)
  have h := Real.rpow_le_rpow (le_max_right _ _) (max_le hh (by norm_num : (0:ℝ) ≤ 3))
    (by norm_num : (0:ℝ) ≤ 7/4)
  have h3 : (3:ℝ)^(7/4:ℝ) ≤ 9 := by
    convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
      (by norm_num : (7/4:ℝ) ≤ ↑(2:ℕ)) using 1
    rw [Real.rpow_natCast]; norm_num
  unfold front P posPow
  linarith only [h,h3]

theorem future_small {x : ℕ} (hx : x ≤ N k) (b : Basis k) : |future x b| ≤ 18 := by
  simp only [future,abs_mul,abs_of_nonneg (front_nn _ _ _),
    abs_of_nonneg (pow_nonneg (theta_nn _ _) _)]
  exact (mul_le_of_le_one_right (mul_nonneg (front_nn _ _ _) (abs_nonneg _)) (pow_le_one₀ (theta_nn _ _) (theta_le _ _))).trans
    ((mul_le_mul (front_le hx (clipped _)) (Taylor.size _) (abs_nonneg _) (by norm_num)).trans
      (by norm_num))

theorem scale_id (x d : ℕ) :
    ((x:ℝ)+anchor (level d)) * (1-theta x (anchor (level d))*(rel d:ℝ)) = x+d := by
  by_cases h : (x:ℝ) + anchor (level d) = 0
  · have hd : (d:ℝ) ≤ anchor (level d) := by exact_mod_cast (size d).1
    rw [h,zero_mul]
    linarith [Nat.cast_nonneg (α:=ℝ) d, Nat.cast_nonneg (α:=ℝ) x]
  rw [mul_sub,mul_one,← mul_assoc,theta,mul_div_cancel₀ _ h,relation]
  ring

theorem rescale (k x d : ℕ) :
    front k x d = front k x (anchor (level d)) *
      (1-theta x (anchor (level d))*(rel d:ℝ))^(7/4:ℝ) := by
  have h : theta x (anchor (level d)) * (rel d:ℝ) ≤ 1 :=
    (mul_le_of_le_one_left (real_rel d).1 (theta_le _ _)).trans (by linarith [(real_rel d).2])
  have he : ((x:ℝ)+d)/N k = ((x:ℝ)+anchor (level d))/N k *
      (1-theta x (anchor (level d))*(rel d:ℝ)) := by
    rw [div_mul_eq_mul_div,scale_id]
  rw [front,P,posPow_of_nonneg _ (by positivity),he,
    Real.mul_rpow (by positivity) (sub_nonneg.mpr h),front,P,
    posPow_of_nonneg _ (by positivity),mul_assoc]

theorem sum_id {d : ℕ} (hd : d ≤ N k) (x : ℕ) :
    (∑ b : Basis k, future x b * (past d b:ℝ)) =
      front k x (anchor (level d)) *
      Taylor.poly (degree k) (theta x (anchor (level d)) * (rel d:ℝ)) := by
  let j : Fin (levels k) := ⟨level d,fits hd⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Taylor.poly,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [future,past,j,↓reduceIte,Rat.cast_pow,mul_pow]
    ring
  · intro i _ hi
    have h : i.val ≠ level d := fun e => hi (Fin.ext e)
    simp [past,h]

theorem approx {x d : ℕ} (hx : x ≤ N k) (hd : d ≤ N k) :
    |front k x d - ∑ b : Basis k, future x b * (past d b:ℝ)| ≤ 72/(D k:ℝ) := by
  have hp : anchor (level d) ≤ N k := clipped ⟨_,fits hd⟩
  have hu : theta x (anchor (level d)) * (rel d:ℝ) ∈ Set.Icc 0 (1/2:ℝ) :=
    ⟨mul_nonneg (theta_nn _ _) (real_rel d).1,
      (mul_le_of_le_one_left (real_rel d).1 (theta_le _ _)).trans (real_rel d).2⟩
  rw [sum_id hd,rescale,← mul_sub,abs_mul,abs_of_nonneg (front_nn _ _ _)]
  refine (mul_le_mul (front_le hx hp) (Taylor.error (degree k) hu) (abs_nonneg _) (by norm_num)).trans ?_
  unfold D
  push_cast
  exact le_of_eq (by ring)

end
end Impact.Fast.Band
