import Impact.Floor.Forms
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h : ℝ}

theorem norm_weight (hn : Step n h) {m : ℕ} (hm : m ≤ n) :
    rad h ^ 2 * (∑ j ∈ range m, weight j ^ 2) ≤ 8*h := by
  have ht := (energy_W m).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)) (by norm_num))
  have hw : Real.sqrt h * Real.sqrt n = 1 := by
    rw [← Real.sqrt_mul hn.pos.le,mul_comm,hn.eq,Real.sqrt_one]
  apply (mul_le_mul_of_nonneg_left ht (sq_nonneg (rad h))).trans
  rw [rad_root hn.pos.le]
  linarith only [congrArg (fun t => h*t) hw]

theorem lead_sq (hn : Step n h) (z : Fin n → ℝ) (i : Fin n) :
    lead h z i ^ 2 ≤ 8 * (∑ j, h * z j ^ 2) := by
  have hm := sum_lead (fun l => weight l ^ 2) (by
    intro l hl; simp [weight_zero hl]) i
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun j : Fin n => weight ((i:ℤ)-j)) z
  rw [lead,mul_pow]
  apply (mul_le_mul_of_nonneg_left hc (sq_nonneg (rad h))).trans
  rw [← mul_assoc,hm,← mul_sum,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_weight hn i.isLt)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem lag_sq (hn : Step n h) (z : Fin n → ℝ) (i : Fin n) :
    lag h z i ^ 2 ≤ 8 * (∑ j, h * z j ^ 2) := by
  rw [lag_rev,← Equiv.sum_comp Fin.revPerm (fun j => h * z j ^ 2)]
  exact lead_sq hn _ _

theorem before_sq (hn : Step n h) (w : Fin n → Mix) (i : Fin n) :
    lead h (readZ w) i ^ 2 ≤ 8 * (equal n hn.nat).B w := by
  apply (lead_sq hn _ _).trans
  simp only [Tiles.B,len hn]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (w k).z_sq hn.pos.le) (by norm_num)

theorem after_sq (hn : Step n h) (w : Fin n → Mix) (i : Fin n) :
    lag h (readX w) i ^ 2 ≤ 8 * (equal n hn.nat).A w := by
  apply (lag_sq hn _ _).trans
  simp only [Tiles.A,len hn]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (w k).x_sq hn.pos.le) (by norm_num)

theorem cheap (hn : Step n h) (w : Fin n → Mix) {s : ℝ} (hs : 1/50 ≤ s)
    (he : (equal n hn.nat).J w + s * (equal n hn.nat).D w < 0) :
    1/40000 ≤ (equal n hn.nat).B w := by
  by_contra! hb
  have hp : -(1/50)*(equal n hn.nat).B w ≤ (equal n hn.nat).J w := by
    rw [Tiles.J,front hn,Tiles.B]
    simp only [len hn,mul_sum,mul_left_comm (-(1/50:ℝ)) h]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ hn.pos.le
    have hu : |lead h (readZ w) i| ≤ 1/50 := by
      nlinarith only [sq_abs (lead h (readZ w) i),before_sq hn w i,hb]
    change _ ≤ (w i).x * lead h (readZ w) i
    have ht := mul_le_mul (w i).x_abs hu (abs_nonneg _) (w i).bn
    rw [←abs_mul] at ht
    linarith only [(abs_le.mp ht).1]
  have ht := mul_le_mul_of_nonneg_right hs ((equal n hn.nat).D_nn w)
  rw [Tiles.D_eq] at he ht
  linarith only [he,hp,ht,(equal n hn.nat).A_nn w]

end Impact.Floor
