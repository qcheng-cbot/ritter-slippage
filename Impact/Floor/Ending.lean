import Impact.Floor.Holder
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix}
variable {i j : Fin n}

def toEnd (h : ℝ) (i : Fin n) := (↑(n-i.val):ℝ)*h

theorem toEnd_eq (hn : Step n h) (i : Fin n) : toEnd h i = 1-(i:ℝ)*h := by
  rw [toEnd,Nat.cast_sub i.isLt.le,sub_mul,hn.eq]

theorem toEnd_ge (hn : Step n h) (i : Fin n) : h ≤ toEnd h i := by
  have he : (1:ℝ) ≤ ↑(n-i.val) := by exact_mod_cast (show 1 ≤ n-i.val by omega)
  exact le_mul_of_one_le_left hn.pos.le he

theorem toEnd_le (hn : Step n h) (i : Fin n) : toEnd h i ≤ 1 := by
  rw [toEnd_eq hn]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hn.pos.le)

theorem dist_end (hn : Step n h) (i j : Fin n) :
    distR h i j = rad (toEnd h j-toEnd h i) := by
  rw [distR,toEnd_eq hn,toEnd_eq hn]
  congr 1;ring

theorem Station.y_move (hw : Station h s g L w) (i j : Fin n) :
    |Y h g L w i - Y h g L w j| ≤ 10^11*distR h i j := by
  rw [Y,Y,add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_pos hw.gp]
  linarith only [mul_le_mul hw.hi (lead_move h hw.z i j) (abs_nonneg _) (by norm_num),
    show 0 ≤ distR h i j from rad_nn _]

theorem Station.q_move (hw : Station h s g L w) (i j : Fin n) :
    |Q h g w i - Q h g w j| ≤ 10^11*distR h i j := by
  rw [Q,Q,←mul_sub,abs_mul,abs_of_pos hw.gp]
  linarith only [mul_le_mul hw.hi (lag_move h hw.x i j) (abs_nonneg _) (by norm_num),
    show 0 ≤ distR h i j from rad_nn _]

def Late (h : ℝ) (i : Fin n) := toEnd h i ≤ 1/10^104

theorem Late.top (hi : Late h i) (hn : Step n h) : rad (toEnd h i) ≤ 1/10^78 := by
  apply (pow_le_pow_iff_left₀ (rad_nn _) (by norm_num : (0:ℝ) ≤ 1/10^78)
    (by decide : 4 ≠ 0)).mp
  have hp := hn.pos.le.trans (toEnd_ge hn i)
  rw [rad_four hp]
  exact (pow_le_pow_left₀ hp hi 3).trans (by norm_num)

theorem Late.field (hi : Late h i) (hw : Station h s g L w) :
    |Q h g w i| ≤ 1/10^60 := by
  rw [Q,abs_mul,abs_of_pos hw.gp]
  have ht := mul_le_mul hw.hi (future_bound h hw.x i) (abs_nonneg _) (by norm_num)
  have hk := hi.top hw.step
  unfold toEnd at hk
  linarith only [ht,hk]

theorem Late.move (hi : Late h i) (hj : Late h j) (hw : Station h s g L w) :
    |Y h g L w i - Y h g L w j| ≤ 1/10^60 := by
  have he := hw.y_move i j
  rw [dist_end hw.step,sub_eq_add_neg (toEnd _ _)] at he
  have ht := rad_sum (toEnd h j) (-toEnd h i)
  rw [rad_rev] at ht
  linarith only [he,ht,hi.top hw.step,hj.top hw.step]

end Impact.Floor
