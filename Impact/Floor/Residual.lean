import Impact.Floor.Budget
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix} {i j : Fin n}

theorem Station.dx_b (hw : Station h s g L w) (i : Fin n) :
    |dx h w i| ≤ 2*h*100000000 := by
  have hn := hw.step
  have he := hn.range_amp i
  rw [dx,abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (base_nn h i)) he.1)]
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left (hn.base_le i) (by norm_num : (0:ℝ) ≤ 2))
    he.2 he.1 (by norm_num)
  rw [mul_one] at ht
  exact mul_le_mul ht (hw.x i) (abs_nonneg _) (by have := hn.pos;positivity)

theorem Station.dz_b (hw : Station h s g L w) (i : Fin n) :
    |dz h w i| ≤ amp h i*10000 := by
  rw [dz,abs_mul,abs_of_nonneg (hw.step.range_amp i).1]
  exact mul_le_mul_of_nonneg_left (hw.z i) (hw.step.range_amp i).1

theorem Station.ez_b (hw : Station h s g L w) (i : Fin n) :
    |ez h w i| ≤ h*amp h i*10000 := by
  rw [ez,abs_mul]
  exact mul_le_mul (hw.step.trans_by i) (hw.z i) (abs_nonneg _)
    (mul_nonneg hw.step.pos.le (hw.step.range_amp _).1)

theorem remainder_bound (hn : Small n h) (hw : Station h s g L w)
    (i j : Fin n) (b c : Fin 2) :
    (moved hn w (i,b)).x*(moved hn w (j,c)).z ≤
      readX w i*readZ w j + signB b*dx h w i*readZ w j +
        readX w i*(signB c*dz h w j) + 10^13*h*amp h j := by
  have hd : |signB b*dx h w i| ≤ 2*h*100000000 := by
    rw [abs_mul,signB_abs,one_mul];exact hw.dx_b _
  have hz : |signB c*dz h w j| ≤ amp h j*10000 := by
    rw [abs_mul,signB_abs,one_mul];exact hw.dz_b _
  have hx : |readX w i+signB b*dx h w i| ≤ 3*100000000 := by
    apply (abs_add_le _ _).trans
    linarith only [hd, hw.x i, hn.toStep.le]
  have ht := mul_le_mul hd hz (abs_nonneg _) (by have := hn.pos;positivity)
  have hu := mul_le_mul hx (hw.ez_b j) (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at ht hu
  rw [moved_x,moved_z]
  linarith only [(abs_le.mp ht).2,(abs_le.mp hu).2,
    mul_nonneg hn.pos.le (hn.toStep.range_amp j).1]

end Impact.Floor
