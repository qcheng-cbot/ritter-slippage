import Impact.Mesh.Tel
/-! The cost of merging adjacent cells, averaged over the two alignments.
The odd part multiplies an oriented area, not an absolute variation. -/
noncomputable section
namespace Impact.Mesh
open Phase
variable {n : ℕ} {h : ℝ} {R : ℤ → ℝ}

def scale : ℝ := 1000000000000

theorem scale_pos : 0 < scale := by norm_num [scale]

structure Step (n : ℕ) (h : ℝ) : Prop where
  nat : 1 ≤ n
  pos : 0 < h
  eq : (n:ℝ)*h = 1

theorem Step.le (hn : Step n h) : h ≤ 1 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn.nat
  linarith only [mul_le_mul_of_nonneg_right h1 hn.pos.le,hn.eq]

def Supported (n : ℕ) (R : ℤ → ℝ) := ∀ j, j < -(n:ℤ) ∨ (n:ℤ) < j → R j = 0

structure Lags (n : ℕ) (h : ℝ) (R : ℤ → ℝ) : Prop where
  van : Supported n R
  bound : |R 0| ≤ scale
  symm : ∀ j : ℤ, 1 ≤ j → R j + R (-j) - 2*R 0 ≤ scale * rad (j*h)
  skew : ∀ j : ℤ, 1 ≤ j → |R j - R (-j)| ≤ scale * rad (j*h)

theorem Lags.start (hl : Lags n h R) :
    diff 1 * (R 1-R 0) + diff (-1)*(R (-1)-R 0) ≤ 4 * (scale*rad h) := by
  have A := hl.symm 1 le_rfl
  have B := hl.skew 1 le_rfl
  rw [Int.cast_one,one_mul] at A B
  have hc : 0 ≤ scale * rad h := mul_nonneg scale_pos.le (rad_nn _)
  have h1 := (abs_le.mp (diff_bound 1))
  have h2 := (abs_le.mp (diff_bound (-1)))
  have he : |diff 1 - diff (-1)| ≤ 4 := by rw [abs_le];constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  have hm := mul_le_mul he B (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  linarith only [mul_le_mul_of_nonneg_left A diff_start,(le_abs_self _).trans hm,
    mul_le_mul_of_nonneg_right h1.2 hc,mul_le_mul_of_nonneg_right h2.2 hc]

theorem Lags.tail (hl : Lags n h R) (hn : Step n h) :
    (∑ j ∈ Finset.Icc 2 (n:ℤ), diff j*(R j-R 0)) ≤ 2*(scale*rad h) := by
  have hr := rad_nn h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (moments hn.nat).1 (mul_nonneg scale_pos.le hr))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h2 := (Finset.mem_Icc.mp hi).1
  have h1 : 1 ≤ i := by omega
  have hR : R i - R 0 ≤ scale * rad (i*h) := by
    linarith only [hl.symm i h1,(abs_le.mp (hl.skew i h1)).2]
  have hi1 : 1 ≤ (i:ℝ) := by exact_mod_cast h1
  have he : rad i ≤ (i:ℝ) := by
    rw [rad_eq (by linarith)]
    exact (Real.rpow_le_rpow_of_exponent_le hi1 (show (3/4:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  rw [rad_mul] at hR
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hr) scale_pos.le
  linarith only [mul_le_mul_of_nonneg_left (hR.trans hv) (diff_nn h2)]

theorem Lags.gain (hl : Lags n h R) (hn : Step n h) :
    (∑' j : ℤ, diff j*R j) ≤ 8*(scale*rad h) := by
  have hz : ∀ j ∉ Finset.Icc (-1:ℤ) n, diff j * R j = 0 := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    by_cases h : j < -1
    · rw [diff_neg h,zero_mul]
    rw [hl.van _ (by omega),mul_zero]
  rw [tsum_eq_sum hz]
  have ht := hn.nat
  rw [start_Icc (by omega),show (-1:ℤ)+1=0 by decide,start_Icc (by omega),
    zero_add,start_Icc (by omega),show (1:ℤ)+1=2 by decide]
  have hv := hl.tail hn
  simp_rw [mul_sub] at hv
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hv
  have hc := congrArg (fun x => x*R 0) (offset_sum ht)
  have ⟨_,hm,he⟩ := moments ht
  have hu : aux n - aux (n+1) ≤ 2*rad h := by
    have ha := mul_le_mul_of_nonneg_right he hn.pos.le
    linarith only [ha,congrArg (fun t => t*(aux n - aux (n+1))) hn.eq,rad_small hn.pos.le hn.le]
  linarith only [hl.start,hv,hc,mul_le_mul_of_nonneg_left (abs_le.mp hl.bound).1 hm,
    mul_le_mul_of_nonneg_right hu scale_pos.le]

end Impact.Mesh
