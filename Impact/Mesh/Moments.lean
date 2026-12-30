import Impact.Mesh.Track
/-! Correlations of projected moments. Cancellation of translations
will later convert three-point areas into a bound on the odd part. -/
noncomputable section
open Finset
namespace Impact.Mesh
open Phase
variable {x z : ℤ → ℝ} {n : ℕ} {h : ℝ} {j : ℤ}

def cross (x z : ℤ → ℝ) (j i : ℤ) := x (i+j)*z i - x i*z (i+j)
def sym (x z : ℤ → ℝ) (j i : ℤ) := (x (i+j)-x i)*(z i-z (i+j))
def triangle (x z : ℤ → ℝ) (j i : ℤ) :=
  turn (x i) (z i) (x (i+j)) (z (i+j)) (x (i+2*j)) (z (i+2*j))

theorem Short.cross (hz : Short z) (x : ℤ → ℝ) (j : ℤ) : Short (Mesh.cross x z j) := by
  obtain ⟨n,hn⟩ := hz
  refine ⟨n+j.natAbs,fun i hi => ?_⟩
  rw [Mesh.cross,hn i (by omega),hn (i+j) (by omega)]
  ring

theorem back (h : ℝ) (x z : ℤ → ℝ) (j : ℤ) :
    h*(∑' i, x i*z (i+j)) = corr h x z (-j) := by
  simpa only [add_zero,zero_sub] using corr_shift h x z 0 j

theorem cross_sum (hz : Short z) (x : ℤ → ℝ) (j : ℤ) (h : ℝ) :
    h * (∑' i, cross x z j i) = corr h x z j - corr h x z (-j) := by
  have ha : Summable (fun i => x (i+j)*z i) := (hz.left _).sum
  have hb : Summable (fun i => x i*z (i+j)) := ((hz.shift j).left _).sum
  unfold cross
  rw [ha.tsum_sub hb,mul_sub,back]
  rfl

theorem sym_sum (hz : Short z) (x : ℤ → ℝ) (j : ℤ) (h : ℝ) :
    h * (∑' i, sym x z j i) = corr h x z j + corr h x z (-j) - 2*corr h x z 0 := by
  have ha : Summable (fun i => x (i+j)*z i) := (hz.left _).sum
  have hb : Summable (fun i => x i*z (i+j)) := ((hz.shift j).left _).sum
  have hc : Summable (fun i => x i*z i) := (hz.left _).sum
  have hd : Summable (fun i => x (i+j)*z (i+j)) := ((hz.shift j).left _).sum
  have he (i) : sym x z j i = x (i+j)*z i + x i*z (i+j) - (x i*z i+x (i+j)*z (i+j)) := by
    unfold sym
    ring
  simp_rw [he]
  rw [(ha.add hb).tsum_sub (hc.add hd),ha.tsum_add hb,hc.tsum_add hd,trans_sum (fun i => x i*z i),
    mul_sub,mul_add,back]
  simp only [corr,add_zero]
  ring

theorem triangle_sum (hz : Short z) (x : ℤ → ℝ) (j : ℤ) (h : ℝ) :
    h * (∑' i, triangle x z j i) =
      2*(corr h x z j - corr h x z (-j)) - (corr h x z (2*j) - corr h x z (-(2*j))) := by
  have ha := hz.cross x j
  have he (i) : triangle x z j i = cross x z j i + cross x z j (i+j) - cross x z (2*j) i := by
    simp only [triangle,turn,cross,show i+j+j=i+2*j by omega]
    ring
  simp_rw [he]
  rw [(ha.sum.add (ha.shift j).sum).tsum_sub (hz.cross x (2*j)).sum,
      ha.sum.tsum_add (ha.shift j).sum,trans_sum,mul_sub,mul_add,cross_sum hz,cross_sum hz]
  ring

theorem Track.box (ht : Track n h x z) (i j : ℤ) :
    |x i-x j| ≤ 2400 ∧ |z i-z j| ≤ 2400 := by
  exact ⟨(abs_sub _ _).trans (by linarith only [ht.xb i,ht.xb j]),
    (abs_sub _ _).trans (by linarith only [ht.zb i,ht.zb j])⟩

theorem Track.diag (ht : Track n h x z) : |corr h x z 0| ≤ 3000000 := by
  have he : ∀ i ∉ Icc 0 (n:ℤ), x i*z i = 0 := by
    intro i hi
    simp only [mem_Icc] at hi
    rw [ht.xp i (by omega),zero_mul]
  have hb : |∑ i ∈ Icc 0 (n:ℤ), x i*z i| ≤ ((n:ℝ)+1)*1440000 := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ Icc 0 (n:ℤ), (1440000:ℝ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact (mul_le_mul (ht.xb i) (ht.zb i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
      _ = _ := by simp [Int.card_Icc]
  simp only [corr,add_zero,tsum_eq_sum he,abs_mul,abs_of_pos ht.step.pos]
  linarith only [mul_le_mul_of_nonneg_left hb ht.step.pos.le,ht.step.le,ht.step.eq]

end Impact.Mesh
