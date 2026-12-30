import Impact.Mesh.Chain
/-! Prefix control removes the factor lost by discarding half the
origins. All three terminal errors decrease by a factor of two per step. -/
noncomputable section
namespace Impact.Mesh
open Phase
variable {f : ℝ → ℝ → ℝ} {h b : ℝ} {n : ℕ}

theorem rad_div (h : ℝ) (hb : 0 < b) : rad (h/b^8) = rad h / b^6 := by
  have hu : rad (b^8) = b^6 := by
    rw [rad_eq (by positivity),← Real.rpow_natCast_mul hb.le,
      show ((8:ℕ):ℝ)*(3/4)=↑(6:ℕ) by norm_num,Real.rpow_natCast]
  rw [eq_div_iff (by positivity),←hu,←rad_mul,div_mul_cancel₀ _ (by positivity)]

theorem cancel (h : ℝ) (hb : 0 < b) :
    b^8 * (b^3*(allowance (h/b^8) + 2*scale*rad (h/b^8/b^8)) +
      scale*(1/b^3)*rad (h/b^8)) =
    (allowance h + 3*scale*rad h) / b := by
  unfold allowance
  rw [rad_div (h/b^8) hb,rad_div h hb]
  field_simp
  ring

theorem Loss.speed (hf : Loss f) (hn : Step n h) (m : ℕ) :
    f h 0 - allowance h ≤ (allowance h + 3*scale*rad h)/2^m := by
  have ha := hf.line hn (m*8)
  have hb := hf.prefix_bound (hn.subdivide (m*8)) (m*5) (m*3)
  rw [show m*5+m*3=m*8 by omega,pow_mul,pow_mul (2:ℝ) m 3] at hb
  rw [pow_mul] at ha
  have hp : 0 ≤ allowance (h/(2^m)^8) := by unfold allowance scale;positivity
  apply ha.trans
  apply le_trans (mul_le_mul_of_nonneg_left (le_trans (sub_le_self _ hp) hb)
    (by positivity : (0:ℝ) ≤ (2^m)^8))
  exact (cancel h (b:=2^m) (by positivity)).le

theorem Loss.bound (hf : Loss f) (hn : Step n h) :
    f h 0 ≤ allowance h := by
  by_contra! hbad
  have hpos := sub_pos.mpr hbad
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt
    ((allowance h+3*scale*rad h)/(f h 0-allowance h)) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hpos] at hm
  have hi := hf.speed hn m
  rw [le_div_iff₀ (by positivity)] at hi
  linarith only [hi,hm]

end Impact.Mesh
