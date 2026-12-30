import Impact.Weave.Decay
/-! An exact decomposition of the signed lag bill and bounds on its three coefficients. -/
noncomputable section
namespace Impact.Weave
open Mesh Finset
variable {n a N : ℕ} {h D : ℝ} {x z R : ℤ → ℝ}

def residual (R : ℤ → ℝ) (N : ℕ) :=
  ∑ j ∈ Icc 2 (N:ℤ), (evenPart R j + excess R j)*diff j

def tailWeight (N : ℕ) :=
  aux N + (N:ℝ)*(aux N-aux (N+1))

theorem aux_origin : diff 1 - diff (-1) + (2*aux 1 - aux 2) = 0 := by
  have hm : aux (-1) = 0 := by
    rw [aux,if_neg (by decide),weight_zero (by decide),zero_div]
  have h2 : aux (-2) = 0 := by
    rw [aux,if_pos (by decide),weight_zero (by decide),weight_zero (by decide),weight_zero (by decide)]
    norm_num
  norm_num [diff,hm,h2]
  ring

theorem signed_sum (hn : 1 ≤ N) :
    diff 1 - diff (-1) + (∑ j ∈ Icc 2 (N:ℤ), (j:ℝ)*diff j) = -tailWeight N := by
  rw [moment_sum hn,tailWeight]
  linarith only [aux_origin]

theorem diff_gap : 1/50 ≤ diff 1 + diff (-1) := by
  have h := diff_odd 0
  have h' := diff_odd (-1)
  norm_num [weight_zero (j:=-1) (by decide),weight_diag,weight_one] at h h'
  linarith only [h,h',rho_bounds.2,sq_nonneg (6/7-ρ)]

theorem finite_decomp (hn : 1 ≤ N) (R : ℤ → ℝ) :
    2*(∑ j ∈ Icc (-1:ℤ) N, diff j*R j) =
      (diff 1+diff (-1))*evenPart R 1 + residual R N -
        tailWeight N * oddPart R 1 - 2*(aux N-aux (N+1))*R 0 := by
  have he (j : ℤ) : (evenPart R j+excess R j)*diff j =
      2*(diff j * R j) - 2*R 0*diff j - (j*diff j)*oddPart R 1 := by
    unfold evenPart excess oddPart
    ring
  rw [start_Icc (by omega),show (-1:ℤ)+1=0 by decide,start_Icc (by omega),
    zero_add,start_Icc (by omega),show (1:ℤ)+1=2 by decide,residual]
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←sum_mul]
  have ha := congrArg (fun t => t*R 0) (offset_sum hn)
  have hb := congrArg (fun t => t*oddPart R 1) (signed_sum hn)
  unfold evenPart oddPart at *
  linarith only [ha,hb]

theorem Tension.residual_le (ht : Tension n h D x z) (hn : 1 ≤ N)
    (ha : (N:ℤ) ≤ 2^a) : residual (corr h x z) N ≤ 16*(h*D) := by
  refine le_trans ?_ (show (∑ j ∈ Icc 2 (N:ℤ), ((j:ℝ)*diff j +
      2*((credit a j:ℝ)*diff j)))*(h*D) ≤ 16*(h*D) from ?_)
  · rw [sum_mul]
    apply sum_le_sum
    intro j hj
    have ⟨h1,h2⟩ := mem_Icc.mp hj
    have hu := add_le_add (ht.evenPart (j:=j) (by omega))
      (le_abs_self _ |>.trans (ht.excess (by omega) (h2.trans ha)))
    linarith only [mul_le_mul_of_nonneg_right hu (diff_nn h1)]
  · rw [sum_add_distrib,←mul_sum]
    apply mul_le_mul_of_nonneg_right _ ht.nonneg
    linarith only [(moments hn).1,credit_total a N]

theorem long_enough (hn : Step n h) :
    ∃ N : ℕ, n ≤ N ∧ tailWeight N ≤ 2*h := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (n:ℝ) (by norm_num : (1:ℝ) < 7/6)
  have he : n ≤ 2^(a+1) := by
    have hh : (n:ℝ) ≤ 2^(a+1) :=
      ha.le.trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (7/6:ℝ) ≤ 2) a).trans
        (pow_le_pow_right₀ (by norm_num) (by omega)))
    exact_mod_cast hh
  refine ⟨2^(a+1),he,?_⟩
  have hf : (6/7:ℝ)^a ≤ h := by
    calc
      _ = ((7/6:ℝ)^a)⁻¹ := by rw [← inv_pow];norm_num
      _ ≤ (n:ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hn.nat) ha.le
      _ = h := by rw [←one_div,hn.width]
  have hh := tail_aux a
  unfold tailWeight
  push_cast at hh ⊢
  linarith only [hh,hf]

end Impact.Weave
