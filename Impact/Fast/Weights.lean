import Impact.Fast.Corner
import Impact.Compute
import Impact.Approximate
/-! Uniform low-rank approximation across an arbitrary time cut.
All four primitive corners, including the shared endpoint, are covered. -/
namespace Impact.Fast
variable {k : ℕ}
open Band

abbrev Index (k : ℕ) := Fin (N k)

def pastDiff (p : ℕ) (j : Index k) (b : Basis k) : ℚ :=
  past (p - j.val) b - past (p - (j.val+1)) b

noncomputable section

def futureDiff (p : ℕ) (i : Index k) (b : Basis k) :=
  future (i.val+1-p) b - future (i.val-p) b

def matrix (i j : Index k) := W ((equal (N k) (N_pos k)).cell i)
  ((equal (N k) (N_pos k)).cell j)

theorem matrix_le (i j : Index k) : |matrix i j| ≤ 1 := by
  let p := equal (N k) (N_pos k)
  have h0 : 0 ≤ matrix i j := W_nn _ _
  rw [abs_of_nonneg h0]
  have h1 : matrix i j ≤ ∑ h, W (p.cell i) (p.cell h) :=
    Finset.single_le_sum (f:=fun h => W (p.cell i) (p.cell h)) (fun _ _ => W_nn _ _)
      (Finset.mem_univ j)
  refine h1.trans ((Finset.single_le_sum (f:=fun a => ∑ h, W (p.cell a) (p.cell h))
    (fun _ _ => Finset.sum_nonneg fun _ _ => W_nn _ _) (Finset.mem_univ i)).trans ?_)
  rw [total_W]
  norm_num

theorem matrix_eq (i j : Index k) :
    matrix i j =
      P (((i.val:ℝ)+1)/(N k) - (j.val:ℝ)/(N k)) -
      P (((i.val:ℝ)+1)/(N k) - ((j.val:ℝ)+1)/(N k)) -
      P ((i.val:ℝ)/(N k) - (j.val:ℝ)/(N k)) +
      P ((i.val:ℝ)/(N k) - ((j.val:ℝ)+1)/(N k)) := by
  simp [matrix,W,equal,Tiles.uniform,Tiles.chain,unit,Cell.len,div_eq_mul_inv]

theorem matrix_zero {i j : Index k} (h : i.val < j.val) : matrix i j = 0 := by
  have hl : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  rw [matrix_eq,P_zero (sub_nonpos.mpr (div_le_div_of_nonneg_right hl (by positivity))),
    P_zero (sub_nonpos.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))),
    P_zero (sub_nonpos.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))),
    P_zero (sub_nonpos.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))]
  ring

theorem future_bound (p : ℕ) (i : Index k) (b : Basis k) :
    |futureDiff p i b| ≤ 36 :=
  (abs_sub _ _).trans ((add_le_add
    (future_small (x:=i.val+1-p) (by omega) b)
    (future_small (x:=i.val-p) (by omega) b)).trans (by norm_num))

theorem past_bound (p : ℕ) (j : Index k) (b : Basis k) :
    |(pastDiff p j b:ℝ)| ≤ 2 := by
  rw [pastDiff,Rat.cast_sub]
  exact (abs_sub _ _).trans ((add_le_add (past_small (p-j.val) b)
    (past_small (p-(j.val+1)) b)).trans (by norm_num))

theorem corner_eq (k : ℕ) {i j p : ℕ} (hi : p ≤ i) (hj : j ≤ p) :
    P ((i:ℝ)/N k - (j:ℝ)/N k) = front k (i-p) (p-j) := by
  rw [front,Nat.cast_sub hi,Nat.cast_sub hj,← sub_div]
  congr 2
  ring

theorem matrix_approx {p : ℕ} {i j : Index k} (hi : p ≤ i.val) (hj : j.val < p) :
    |matrix i j - ∑ b : Basis k, futureDiff p i b * (pastDiff p j b:ℝ)| ≤
      288/(D k:ℝ) := by
  have he (u v : ℕ) (hu : p ≤ u) (hu' : u ≤ N k) (hv : v ≤ p) :
      |P ((u:ℝ)/N k - (v:ℝ)/N k) -
        ∑ b : Basis k, future (u-p) b * (past (p-v) b:ℝ)| ≤ 72/(D k:ℝ) := by
    rw [corner_eq k hu hv]
    exact approx (by omega) (by omega)
  have A := he (i.val+1) j.val (by omega) i.isLt hj.le
  have B := he (i.val+1) (j.val+1) (by omega) i.isLt hj
  have C := he i.val j.val hi i.isLt.le hj.le
  have E := he i.val (j.val+1) hi i.isLt.le hj
  simp only [Nat.cast_add,Nat.cast_one] at A B C E
  rw [matrix_eq]
  simp only [futureDiff,pastDiff,Rat.cast_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
  apply abs_le.mpr
  have hr : 288/(D k:ℝ) = 4*(72/(D k:ℝ)) := by ring
  constructor <;> linarith only [hr,abs_le.mp A,abs_le.mp B,abs_le.mp C,abs_le.mp E]

end
end Impact.Fast
