import Impact.Basic
/-!
Causal quarter-power decay. The kernel is assigned value zero at the origin,
which does not change the integrals. Its two primitives give exact rectangles.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


def posPow (r x : ℝ) := (max x 0) ^ r

theorem posPow_of_nonpos {r x : ℝ} (hr : r ≠ 0) (hx : x ≤ 0) : posPow r x = 0 := by
  rw [posPow, max_eq_right hx, Real.zero_rpow hr]

theorem posPow_of_nonneg {x : ℝ} (r : ℝ) (hx : 0 ≤ x) : posPow r x = x ^ r := by
  rw [posPow, max_eq_left hx]

theorem posPow_cont {r : ℝ} (hr : 0 ≤ r) : Continuous (posPow r) :=
  (continuous_id.max continuous_const).rpow_const fun _ => Or.inr hr

theorem posPow_ii {r : ℝ} (hr : -1 < r) (hr' : r ≠ 0) (a b : ℝ) :
    IntervalIntegrable (posPow r) volume a b := by
  have he : posPow r = (Ioi (0:ℝ)).indicator (fun x : ℝ => x ^ r) := by
    ext x
    by_cases h : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr h), posPow_of_nonneg r h.le]
    · rw [indicator_of_notMem (mt mem_Ioi.mp h), posPow_of_nonpos hr' (le_of_not_gt h)]
  rw [he, intervalIntegrable_iff]
  exact ((intervalIntegral.intervalIntegrable_rpow' hr).def').indicator measurableSet_Ioi

theorem posPow_prim {r : ℝ} (hr : -1 < r) (hr' : r ≠ 0) (x : ℝ) :
    (∫ t in (0:ℝ)..x, posPow r t) = posPow (r+1) x / (r+1) := by
  have he : r+1 ≠ 0 := by linarith
  rcases le_total 0 x with hx|hx
  · rw [intervalIntegral.integral_congr (g := fun t : ℝ => t ^ r) (by
      rw [uIcc_of_le hx]
      exact fun _ ht => posPow_of_nonneg r ht.1),
      integral_rpow (Or.inl hr), Real.zero_rpow he, sub_zero, posPow_of_nonneg _ hx]
  · rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (0:ℝ)) (by
      rw [uIcc_of_ge hx]
      exact fun _ ht => posPow_of_nonpos hr' ht.2), posPow_of_nonpos he hx]
    simp

theorem posPow_int {r : ℝ} (hr : -1 < r) (hr' : r ≠ 0) (a b : ℝ) :
    (∫ t in a..b, posPow r t) = (posPow (r+1) b - posPow (r+1) a) / (r+1) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (posPow_ii hr hr' 0 a) (posPow_ii hr hr' a b)
  rw [posPow_prim hr hr', posPow_prim hr hr'] at h
  rw [sub_div]
  linarith

def G := posPow (-1 / 4)
def F (x : ℝ) := 4 / 3 * posPow (3 / 4) x
def P (x : ℝ) := 16 / 21 * posPow (7 / 4) x

theorem G_nn (x : ℝ) : 0 ≤ G x := Real.rpow_nonneg (le_max_right _ _) _
theorem F_nn (x : ℝ) : 0 ≤ F x :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg (le_max_right _ _) _)

theorem G_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : G y ≤ G x := by
  unfold G
  rw [posPow_of_nonneg _ hx.le, posPow_of_nonneg _ (hx.le.trans hxy)]
  exact Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)

theorem F_mono : Monotone F := fun _ _ h => mul_le_mul_of_nonneg_left
  (Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl) (by norm_num)) (by norm_num)

theorem G_zero {x : ℝ} (hx : x ≤ 0) : G x = 0 := posPow_of_nonpos (by norm_num) hx
theorem F_zero {x : ℝ} (hx : x ≤ 0) : F x = 0 := by
  rw [F,posPow_of_nonpos (by norm_num) hx, mul_zero]
theorem P_zero {x : ℝ} (hx : x ≤ 0) : P x = 0 := by
  rw [P,posPow_of_nonpos (by norm_num) hx, mul_zero]

theorem G_meas : Measurable G :=
  (measurable_id.max measurable_const).pow_const _
@[fun_prop] theorem F_cont : Continuous F :=
  continuous_const.mul (posPow_cont (by norm_num))
@[fun_prop] theorem P_cont : Continuous P :=
  continuous_const.mul (posPow_cont (by norm_num))

theorem G_ii (a b : ℝ) : IntervalIntegrable G volume a b :=
  posPow_ii (by norm_num) (by norm_num) _ _

theorem G_int (a b : ℝ) : (∫ t in a..b, G t) = F b - F a := by
  unfold G F
  rw [posPow_int (by norm_num) (by norm_num),show (-1/4:ℝ)+1 = 3/4 by norm_num]
  ring

theorem F_int (a b : ℝ) : (∫ t in a..b, F t) = P b - P a := by
  unfold F P
  rw [intervalIntegral.integral_const_mul, posPow_int (by norm_num) (by norm_num),
    show (3/4:ℝ)+1 = 7/4 by norm_num]
  ring

theorem G_intL (d : Cell) (t : ℝ) : IntegrableOn (fun u => G (t-u)) d.dom := by
  have h := (G_ii (t-d.a) (t-d.b)).comp_sub_left t
  rw [sub_sub_cancel,sub_sub_cancel] at h
  exact h.1

theorem G_intR (c : Cell) (u : ℝ) : IntegrableOn (fun t => G (t-u)) c.dom := by
  have h := (G_ii (c.a-u) (c.b-u)).comp_sub_right u
  rw [sub_add_cancel,sub_add_cancel] at h
  exact h.1

theorem row (d : Cell) (t : ℝ) :
    d.mass (fun u => G (t-u)) = F (t-d.a) - F (t-d.b) := by
  rw [Cell.mass_eq, intervalIntegral.integral_comp_sub_left,G_int]
theorem col (c : Cell) (u : ℝ) :
    c.mass (fun t => G (t-u)) = F (c.b-u) - F (c.a-u) := by
  rw [Cell.mass_eq, intervalIntegral.integral_comp_sub_right,G_int]

def W (c d : Cell) := P (c.b - d.a) - P (c.b - d.b) - P (c.a - d.a) + P (c.a - d.b)

theorem W_row (c d : Cell) :
    W c d = c.mass (fun t => d.mass fun u => G (t-u)) := by
  simp only [row]
  rw [c.mass_sub (f:=fun t => F (t-d.a)) (g:= fun t => F (t-d.b)) (by fun_prop) (by fun_prop),Cell.mass_eq,Cell.mass_eq,
    intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_comp_sub_right,
    F_int, F_int, W]
  ring

theorem W_col (c d : Cell) :
    W c d = d.mass (fun u => c.mass fun t => G (t-u)) := by
  simp only [col]
  rw [d.mass_sub (f:=fun u => F (c.b-u)) (g:= fun u => F (c.a-u)) (by fun_prop) (by fun_prop),Cell.mass_eq,Cell.mass_eq,
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left,
    F_int, F_int, W]
  ring

theorem W_nn (c d : Cell) : 0 ≤ W c d :=
  (W_row c d).symm ▸ c.mass_nn (fun _ _ => d.mass_nn fun _ _ => G_nn _)

variable {ι : Type} [Fintype ι] {c d : Cell}

theorem Tiles.sum_W_left (p : Tiles c ι) (d : Cell) :
    ∑ i, W (p.cell i) d = W c d := by
  simp only [W_row,row]
  exact p.sum_mass _ (c.intg (by fun_prop))

theorem Tiles.sum_W_right (p : Tiles d ι) (c : Cell) :
    ∑ i, W c (p.cell i) = W c d := by
  simp only [W_col,col]
  exact p.sum_mass _ (d.intg (by fun_prop))

end Impact
