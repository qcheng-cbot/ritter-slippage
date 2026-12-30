import Impact.Floor.Center
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix}
variable {i : Fin n}

theorem G_bounded {x : ℝ} (hx : 1/2 ≤ x) : G x ≤ 2 := by
  have hp : 0 < x := by linarith
  have ht := G_anti (x:=1) (y:=2*x) (by norm_num) (by linarith)
  rw [G_one,G_scale (by norm_num) hp,G2] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right rho_bounds.1 (G_nn x)]

theorem front_jump (hn : Step n h) (hi : toEnd h i ≤ tiny) :
    rad h*jump i ≤ 2*h := by
  have hh := hi.trans tiny_small
  rw [toEnd_eq hn] at hh
  have ht : 1/2 ≤ ((i:ℝ)+1)*h := by linarith only [hh,hn.pos]
  apply (mul_le_mul_of_nonneg_left (jump_scale i).2 (rad_nn h)).trans
  rw [rad_key hn.pos (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (G_bounded ht) hn.pos.le]

theorem back_jump (hn : Step n h) (hi : toEnd h i ≤ tiny) :
    10^170*h/4 ≤ rad h*jump i.rev := by
  have ht : ((i.rev:ℝ)+1)*h = toEnd h i := by
    rw [toEnd,←Nat.cast_add_one (R:=ℝ),show i.rev.val+1=n-i.val by
      simp only [Fin.val_rev];omega]
  apply le_trans _ (mul_le_mul_of_nonneg_left (jump_scale i.rev).1 (rad_nn h))
  rw [←mul_div_assoc,rad_key hn.pos (by positivity),ht]
  linarith only [mul_le_mul_of_nonneg_left (large_G (hn.pos.trans_le (toEnd_ge hn i)) hi)
    hn.pos.le]

theorem Regular.before_small (hw : Regular h s g L w) (hi : toEnd h i ≤ tiny) :
    |up h (readZ w) i| ≤ 10^115*h := by
  have he := centered hw.step (fun j => (hw.distance hi j).1)
  have ht : |rad h*jump i*readZ w i| ≤ 2*h*10000 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (rad_nn h) (jump_nn _))]
    exact mul_le_mul (front_jump hw.step hi) (hw.z i)
      (abs_nonneg _) (by have hh := hw.step.pos; positivity)
  apply abs_le.mpr
  constructor <;> linarith only [hw.step.pos,(abs_le.mp he).1,(abs_le.mp he).2,
    (abs_le.mp ht).1,(abs_le.mp ht).2]

theorem Regular.after_large (hw : Regular h s g L w) (hi : toEnd h i ≤ tiny) :
    10^143*h ≤ pastEnd h (readX w) i := by
  have he := centered_back hw.step (fun j => (hw.distance hi j).2)
  have ht := mul_le_mul (back_jump hw.step hi) (hw.volume (hi.trans tiny_small))
    (by norm_num) (mul_nonneg (rad_nn _) (jump_nn _))
  linarith only [ht,(abs_le.mp he).1,hw.step.pos]

theorem Regular.gain (hw : Regular h s g L w) (hi : toEnd h i ≤ tiny)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    2*c*readX w i*up h (readZ w) i - readZ w i*pastEnd h (readX w) i ≤
      -(10^129)*h := by
  have hh := hw.step.pos
  have ht := mul_le_mul (hw.positive i (hi.trans tiny_small)) (hw.after_large hi)
    (by positivity) (by linarith only [hw.positive i (hi.trans tiny_small)])
  have hu := mul_le_mul (hw.x i) (hw.before_small hi) (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at hu
  linarith only [hh,ht,mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu) hc,
    mul_le_mul_of_nonneg_right hc' hh.le]

end Impact.Floor
