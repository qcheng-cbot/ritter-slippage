import Impact.Floor.Mass
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n k : ℕ} {h M : ℝ} {i j : Fin n} {z : Fin n → ℝ}

theorem weight_move (hi : j.val < i.val) :
    (∑ l : Fin n, |weight ((i:ℤ)-l)-weight ((j:ℤ)-l)|) ≤
      12*rad ((i:ℝ)-j) := by
  have h1 := sum_le_sum (s:=univ) (fun l _ => clip_bound hi.le l)
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,clip_sum i (Nat.sub_le _ _),
    sum_lead weight (fun _ => weight_zero),sum_lead weight (fun _ => weight_zero)] at h1
  have h2 : (∑ k ∈ range (j.val+1), weight k) ≤ ∑ k ∈ range (i.val+1), weight k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun l _ _ => weight_nn _)
  let m := i.val-j.val
  have h3 : (m:ℝ)+1 ≤ 2*(m:ℝ) := by
    have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by unfold m;omega)
    linarith
  have h4 := rad_order (by positivity) h3
  rw [rad_mul] at h4
  have h5 : rad 2 ≤ 2 := by have hh := rho_bounds.2;unfold ρ at hh;linarith
  have h6 : rad (m+1) ≤ 2*rad m :=
    h4.trans (mul_le_mul_of_nonneg_right h5 (rad_nn _))
  have he := prefix_W (m+1)
  rw [Nat.cast_add,Nat.cast_one] at he
  rw [show (i:ℝ)-j=m by exact (Nat.cast_sub hi.le).symm]
  linarith only [h1,h2,h6,he]

def distR (h : ℝ) (i j : Fin n) := rad (((i:ℝ)-j)*h)

theorem distR_swap (h : ℝ) (i j : Fin n) : distR h i j = distR h j i := by
  unfold distR
  rw [←rad_rev,←neg_mul,neg_sub]

theorem distR_rev (h : ℝ) (i j : Fin n) : distR h i.rev j.rev = distR h j i := by
  unfold distR
  simp only [Fin.val_rev]
  rw [Nat.cast_sub (by omega : i.val+1 ≤ n),Nat.cast_sub (by omega : j.val+1 ≤ n)]
  push_cast;congr 2;ring

theorem lead_move' (h : ℝ) (hz : ∀ j, |z j| ≤ M) (hi : j.val < i.val) :
    |lead h z i-lead h z j| ≤ 12*M*distR h i j := by
  have hm := (abs_nonneg _).trans (hz i)
  rw [lead,lead,←mul_sub,abs_mul,abs_of_nonneg (rad_nn _),←sum_sub_distrib]
  simp only [←sub_mul]
  apply (mul_le_mul_of_nonneg_left (bound_sum hz) (rad_nn _)).trans
  rw [distR,rad_mul]
  linarith only [mul_le_mul_of_nonneg_left (weight_move hi) (mul_nonneg (rad_nn h) hm)]

theorem lead_move (h : ℝ) (hz : ∀ j, |z j| ≤ M) (i j : Fin n) :
    |lead h z i-lead h z j| ≤ 12*M*distR h i j := by
  rcases lt_trichotomy j i with hi|rfl|hi
  · exact lead_move' h hz hi
  · simp [distR]
  rw [abs_sub_comm,distR_swap]
  exact lead_move' h hz hi

theorem lag_move (h : ℝ) (hz : ∀ j, |z j| ≤ M) (i j : Fin n) :
    |lag h z i-lag h z j| ≤ 12*M*distR h i j := by
  rw [lag_rev,lag_rev,distR_swap,←distR_rev]
  exact lead_move h (fun k => hz k.rev) _ _

end Impact.Floor
