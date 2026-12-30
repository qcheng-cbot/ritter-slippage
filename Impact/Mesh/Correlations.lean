import Impact.Mesh.Moments
/-! Bounds on both halves of the correlation. The doubling recursion
terminates when the lag exceeds the length of the trading day. -/
noncomputable section
namespace Impact.Mesh
open Phase
variable {x z : ℤ → ℝ} {n : ℕ} {h : ℝ} {j : ℤ}

theorem Track.out (ht : Track n h x z) (hj : 1 ≤ j)
    (i : ℤ) (hi : i < -2*j ∨ (n:ℤ) < i) : sym x z j i = 0 ∧ triangle x z j i = 0 := by
  simp only [sym,triangle,turn,ht.xp i (by omega),ht.xp (i+j) (by omega),
    ht.xp (i+2*j) (by omega),sub_self,zero_mul,mul_zero,and_self]

theorem Track.symm (ht : Track n h x z) (j : ℤ) (hj : 1 ≤ j) :
    corr h x z j + corr h x z (-j) - 2*corr h x z 0 ≤ scale*rad (j*h) := by
  by_cases he : (n:ℤ) < j
  · have hh : 1 ≤ (j:ℝ)*h := ht.step.eq.symm.trans_le
      (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ j by exact_mod_cast he.le) ht.step.pos.le)
    have hu : 1 ≤ rad (j*h) := by
      rw [rad_eq (zero_le_one.trans hh)]
      exact Real.one_le_rpow hh (by norm_num)
    rw [ht.xp.corr ht.zp h j (Or.inr he),ht.xp.corr ht.zp h (-j) (by omega)]
    unfold scale
    linarith only [hu,(abs_le.mp ht.diag).1]
  have h1 := step_charge ht.step hj (le_of_not_gt he) (sym x z j)
    (fun i hi => (ht.out hj i hi).1) (fun i => by
      apply (le_abs_self _).trans
      rw [sym,abs_mul]
      exact (mul_le_mul (ht.box (i+j) i).1 (ht.box i (i+j)).2 (abs_nonneg _) (by norm_num)).trans
        (by norm_num)) (fun i hi he => by
      obtain ⟨y,q,δ,hd,hu,hx,hz,_⟩ := ht.inside i j hi hj he
      unfold sym
      linarith only [hx.chord hz hd,hu,rad_nn (j*h)])
  rw [←sym_sum ht.zp.short]
  unfold scale
  linarith only [h1,rad_nn (j*h)]

theorem Track.spin (ht : Track n h x z) (hj : 1 ≤ j) (he : j ≤ n) :
    |2*(corr h x z j - corr h x z (-j)) -
      (corr h x z (2*j) - corr h x z (-(2*j)))| ≤ 10000000000*rad (j*h) := by
  have h1 := step_charge ht.step hj he (fun i => |triangle x z j i|)
    (fun i hi => by simp only [(ht.out hj i hi).2,abs_zero]) (fun i => by
      unfold triangle turn
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      have hi := ht.box i (i+j)
      have hk := ht.box (i+2*j) (i+j)
      linarith only [mul_le_mul hi.1 hk.2 (abs_nonneg _) (by norm_num),
        mul_le_mul hi.2 hk.1 (abs_nonneg _) (by norm_num)]) (fun i hi he => by
      obtain ⟨y,q,δ,_,hu,hx,hz,hw⟩ := ht.inside i j hi hj he
      unfold triangle
      linarith only [hx.triangle hz hw,hu,rad_nn (j*h)])
  rw [← triangle_sum ht.zp.short,abs_mul,abs_of_pos ht.step.pos]
  apply le_trans _ h1
  apply mul_le_mul_of_nonneg_left _ ht.step.pos.le
  have hz : ∀ i ∉ Finset.Icc (-2*j) (n:ℤ), triangle x z j i = 0 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    exact (ht.out hj i (by omega)).2
  rw [tsum_eq_sum hz,tsum_eq_sum (s:=Finset.Icc (-2*j) (n:ℤ))
    (fun i hi => by rw [hz i hi,abs_zero])]
  exact Finset.abs_sum_le_sum_abs _ _

theorem Track.skew (ht : Track n h x z) (j : ℤ) (hj : 1 ≤ j) :
    |corr h x z j - corr h x z (-j)| ≤ scale * rad (j*h) := by
  suffices ∀ m : ℕ, ∀ l : ℤ, 1 ≤ l → (n:ℤ) < l+m →
      |corr h x z l - corr h x z (-l)| ≤ scale * rad (l*h) from this n j hj (by omega)
  intro m
  induction m with
  | zero =>
    intro l _ hl
    rw [ht.xp.corr ht.zp h l (by omega),ht.xp.corr ht.zp h (-l) (by omega),sub_zero,abs_zero]
    exact mul_nonneg scale_pos.le (rad_nn _)
  | succ m ih =>
    intro l hl hn
    by_cases he : (n:ℤ) < l
    · rw [ht.xp.corr ht.zp h l (by omega),ht.xp.corr ht.zp h (-l) (by omega),sub_zero,abs_zero]
      exact mul_nonneg scale_pos.le (rad_nn _)
    have ha := abs_le.mp (ht.spin hl (by omega))
    have hb := abs_le.mp (ih (2*l) (by omega) (by omega))
    rw [Int.cast_mul,Int.cast_ofNat,mul_assoc,rad_mul] at hb
    have hc : rad 2 ≤ 12/7 := by have := rho_bounds.2;unfold ρ at this;linarith
    have hd := mul_le_mul_of_nonneg_right hc (rad_nn (l*h))
    unfold scale at *
    apply abs_le.mpr
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hd,rad_nn (l*h)]

theorem Track.lags (ht : Track n h x z) : Lags n h (corr h x z) :=
  ⟨ht.xp.corr ht.zp h,ht.diag.trans (by norm_num [scale]),ht.symm,ht.skew⟩

end Impact.Mesh
