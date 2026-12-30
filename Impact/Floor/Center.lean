import Impact.Floor.Haar
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h : ℝ} {i j : Fin n} {z : Fin n → ℝ}

def up (h : ℝ) (z : Fin n → ℝ) (i : Fin n) :=
  rad h * ∑ j : Fin n, contrast ((i:ℤ)-j)*z j
def pastEnd (h : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  rad h * ∑ j : Fin n, contrast ((j:ℤ)-i)*x j

theorem down_rev (h : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    pastEnd h x i = up h (fun j => x j.rev) i.rev := by
  unfold up pastEnd
  rw [← Equiv.sum_comp Fin.revPerm
      (fun j : Fin n => contrast ((i.rev:ℤ)-j)*x j.rev)]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change _ = contrast ((i.rev:ℤ)-j.rev)*x j.rev.rev
  rw [rev_sub,Fin.rev_rev]

theorem haar_row (i : Fin n) :
    (∑ j : Fin n, |contrast ((i:ℤ)-j)| * rad ((i:ℝ)-j)) ≤ 2*Real.sqrt n := by
  have he := sum_lead (fun a : ℤ => |contrast a| * rad a)
    (by intro a ha;simp [contrast_zero ha]) i
  push_cast at he
  rw [he]
  apply (le_add_of_nonneg_right (mul_nonneg (jump_nn i) (rad_nn i))).trans
  exact (haar_moment i).trans ((G_sum i).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr i.isLt.le)) (by norm_num)))

theorem weighted_haar (hn : Step n h) (i : Fin n) :
    rad h * (∑ j : Fin n, |contrast ((i:ℤ)-j)| * distR h i j) ≤ 2*h := by
  simp only [distR,rad_mul,← mul_assoc,←sum_mul]
  have hw : Real.sqrt h * Real.sqrt n = 1 := by
    rw [← Real.sqrt_mul hn.pos.le,mul_comm,hn.eq,Real.sqrt_one]
  have he := mul_le_mul_of_nonneg_left (haar_row i) (sq_nonneg (rad h))
  rw [rad_root hn.pos.le] at he
  linarith only [he,congrArg (fun t => t*h) hw,congrArg (fun t =>
    t*(∑ j : Fin n, |contrast ((i:ℤ)-j)| * rad ((i:ℝ)-j))) (rad_root hn.pos.le)]

theorem centered (hn : Step n h)
    (hz : ∀ j, |z i-z j| ≤ 10^114*distR h i j) :
    |up h z i - rad h*jump i*z i| ≤ 2*10^114*h := by
  have he := (sum_lead contrast (fun _ => contrast_zero) i).trans (contrast_tel i)
  rw [up,←he,mul_assoc,←mul_sub,sum_mul,←sum_sub_distrib,abs_mul,
    abs_of_nonneg (rad_nn _)]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (rad_nn _)).trans
  calc
    _ ≤ rad h * (∑ j : Fin n, 10^114*(|contrast ((i:ℤ)-j)| * distR h i j)) := by
      apply mul_le_mul_of_nonneg_left _ (rad_nn _)
      refine sum_le_sum fun j _ => ?_
      rw [←mul_sub,abs_mul,abs_sub_comm, mul_left_comm (10^114:ℝ)]
      exact mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
    _ ≤ _ := by
      rw [←mul_sum]
      linarith only [weighted_haar hn i]

theorem centered_back (hn : Step n h)
    (hz : ∀ j, |z i-z j| ≤ 10^114*distR h i j) :
    |pastEnd h z i-rad h*jump i.rev*z i| ≤ 2*10^114*h := by
  rw [down_rev]
  have he := centered (z:=fun j => z j.rev) (i:=i.rev) hn (by
    intro j
    simp only [Fin.rev_rev]
    rw [←distR_rev h j i.rev,Fin.rev_rev,distR_swap]
    exact hz j.rev)
  simp only [Fin.rev_rev] at he
  exact he

end Impact.Floor
