import Impact.Weave.Dues
/-! For a tree of bisected lags, the total charge is a sum of positive parts. -/
noncomputable section
namespace Impact.Weave
open Mesh Finset
variable {h D : ℝ} {n a : ℕ} {j : ℤ} {x z : ℤ → ℝ}

def credit (a : ℕ) (j : ℤ) : ℤ :=
  ∑ i ∈ range a, max (j-2^i) 0

theorem credit_cut (a : ℕ) (j : ℤ) :
    credit (a+1) j = max (j-1) 0 + credit a (j/2) + credit a (j-j/2) := by
  have he (i : ℕ) :
      max (j-2^(i+1)) 0 = max (j/2-2^i) 0 + max (j-j/2-2^i) 0 := by
    rw [pow_succ]
    omega
  unfold credit
  rw [sum_range_succ',pow_zero]
  simp_rw [he]
  rw [sum_add_distrib]
  ring

theorem credit_nn (a : ℕ) (j : ℤ) : 0 ≤ (credit a j:ℝ) := by
  exact_mod_cast (show 0 ≤ credit a j from sum_nonneg (fun _ _ => le_max_right _ _))

def excess (R : ℤ → ℝ) (j : ℤ) :=
  oddPart R j - (j:ℝ)*oddPart R 1

theorem Tension.nonneg (ht : Tension n h D x z) : 0 ≤ h*D :=
  mul_nonneg ht.track.step.pos.le (scale_pos.le.trans ht.big)

theorem Tension.excess (ht : Tension n h D x z) (hj : 1 ≤ j) (hu : j ≤ 2^a) :
    |Weave.excess (corr h x z) j| ≤ 2*(credit a j:ℝ)*(h*D) := by
  induction a generalizing j with
  | zero =>
    rw [pow_zero] at hu
    simp [hu.antisymm hj,Weave.excess,credit]
  | succ a ih =>
    rcases hj.eq_or_lt with he|he
    · rw [←he,Weave.excess,Int.cast_one,one_mul,sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (credit_nn _ _)) ht.nonneg
    rw [pow_succ] at hu
    have h1 := ih (j:=j/2) (by omega) (by omega)
    have h2 := ih (j:=j-j/2) (by omega) (by omega)
    have h3 := ht.oddPart (j:=j/2) (k:=j-j/2) (by omega) (by omega)
    rw [show j/2+(j-j/2) = j by omega] at h3
    rw [credit_cut,max_eq_left (by omega)]
    unfold Weave.excess at *
    push_cast at h1 h2 ⊢
    have h4 := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ j by
      exact_mod_cast (show 2 ≤ j by omega)) ht.nonneg
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4]

end Impact.Weave
