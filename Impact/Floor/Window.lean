import Impact.Floor.Smooth
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix}
variable {i j : Fin n}

set_option exponentiation.threshold 4096

def tiny : ℝ := 1/10^680

theorem tiny_pos : 0 < tiny := by unfold tiny;positivity
theorem tiny_le : tiny ≤ 1/(2*10^104) := by norm_num [tiny]
theorem tiny_small : tiny ≤ 1/10^104 := tiny_le.trans (by norm_num)

theorem large_G {x : ℝ} (hp : 0 < x) (hx : x ≤ tiny) : 10^170 ≤ G x := by
  have h0 := Real.sqrt_pos.mpr hp
  have he : G x ^ 4 = x⁻¹ := by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,G_sq hp,inv_pow,Real.sq_sqrt hp.le]
  apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 10^170)
    (G_nn _) (by decide : 4≠0)).mp
  rw [he]
  exact (show (10^170:ℝ)^4 ≤ tiny⁻¹ by norm_num [tiny]).trans
    (by simpa only [one_div] using one_div_le_one_div_of_le hp hx)

theorem far (hn : Step n h) (hi : toEnd h i ≤ tiny) (hj : ¬Late h j) :
    1/(2*10^104) ≤ distR h i j := by
  rw [dist_end hn]
  have h1 := hi.trans tiny_le
  have h2 : 1/10^104 < toEnd h j := lt_of_not_ge hj
  have h3 := hn.pos.le.trans (toEnd_ge hn i)
  exact le_trans (show 1/(2*10^104) ≤ toEnd h j-toEnd h i by linarith)
    (rad_small (by linarith) (by linarith only [h3,toEnd_le hn j]))

theorem Regular.distance (hw : Regular h s g L w) (hi : toEnd h i ≤ tiny) (j : Fin n) :
    |readZ w i-readZ w j| ≤ 10^114*distR h i j ∧
    |readX w i-readX w j| ≤ 10^114*distR h i j := by
  by_cases he : Late h j
  · have hh : Late h i := hi.trans tiny_small
    have hn : 0 ≤ distR h i j := rad_nn _
    exact ⟨(hw.z_move hh he).trans (mul_le_mul_of_nonneg_right (by norm_num) hn),
      (hw.x_move hh he).trans (mul_le_mul_of_nonneg_right (by norm_num) hn)⟩
  have hd := far hw.step hi he
  exact ⟨(abs_sub _ _).trans ((add_le_add (hw.z i) (hw.z j)).trans (by linarith only [hd])),
    (abs_sub _ _).trans ((add_le_add (hw.x i) (hw.x j)).trans (by linarith only [hd]))⟩

end Impact.Floor
