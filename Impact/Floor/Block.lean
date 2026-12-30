import Impact.Floor.Residual
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix} {i j : Fin n}

def weightRow (hn : Step n h) (i j : Fin n) :=
  W ((equal n hn.nat).cell i) ((equal n hn.nat).cell j)
def payment (hn : Small n h) (w : Fin n → Mix) (i j : Fin n) :=
  ∑ b : Fin 2, ∑ c : Fin 2, partW hn.toStep i j b c *
    (moved hn w (i,b)).x * (moved hn w (j,c)).z

theorem block_bound (hn : Small n h) (hw : Station h s g L w)
    (i j : Fin n) :
    payment hn w i j ≤
      weightRow hn.toStep i j*readX w i*readZ w j +
      (h*rad h*contrast ((i:ℤ)-j)*dx h w i*readZ w j -
        h*rad h*contrast ((i:ℤ)-j)*readX w i*dz h w j) +
        weightRow hn.toStep i j*(10^13*h*amp h j) := by
  have hb (b c : Fin 2) := mul_le_mul_of_nonneg_left (remainder_bound hn hw i j b c)
    (show 0 ≤ partW hn.toStep i j b c from W_nn _ _)
  have he := add_le_add (add_le_add (hb 0 0) (hb 0 1)) (add_le_add (hb 1 0) (hb 1 1))
  simp only [signB_zero,signB_one] at he
  simp only [payment,Fin.sum_univ_two,weightRow,←part_add hn.toStep,←part_sub hn.toStep]
  rw [part_eq hn.toStep] at he ⊢
  linarith only [he]

theorem payment_sum (hn : Small n h) (w : Fin n → Mix) :
    (duo hn.toStep).J (moved hn w) = ∑ i, ∑ j, payment hn w i j := by
  simp only [Tiles.J,Tiles.mat,Fintype.sum_prod_type,payment,partW]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem col_size (hn : Step n h) (j : Fin n) :
    (∑ i, weightRow hn i j) ≤ 3*h := by
  have hf := future_bound (z:=fun _ : Fin n => 1) (M:=1) h (by simp) j
  have hb : rad (toEnd h j) ≤ 1 := by
    have ht := rad_order (hn.pos.le.trans (toEnd_ge hn j)) (toEnd_le hn j)
    rwa [show rad 1 = 1 by simp [rad]] at ht
  simp only [weightRow,entry hn,←mul_sum]
  simp only [lag,mul_one] at hf
  unfold toEnd at hb
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hf).2 hn.pos.le,
    mul_le_mul_of_nonneg_left hb hn.pos.le]

end Impact.Floor
