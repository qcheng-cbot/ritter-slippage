import Impact.Radical
import Impact.Scan
/-!
The executable arithmetic for each candidate is independent of the
real-valued formula in Table. The following equalities connect them.
-/
namespace Impact.Numeric
open Net
variable {n M : ℕ}

def qt (M : ℕ) : ℚ := 1 / ((M:ℚ) + 2)
def qtme (a : SideCode n M) (i : Fin n) := (((a.2 i).val:ℚ)+1) * qt M
def qc (a : SideCode n M) (i : Fin n) := ((a.1 i).val:ℚ) * qt M
def qp (a b : SideCode n M) (i : Fin n) := qc a i * ∑ j, qc b j
def qe (a b : SideCode n M) (i : Fin n) := qp a b i ^ 2 / qtme a i
def qq (a b : SideCode n M) (i : Fin n) := rad (const (qtme a i * qp a b i))

def qX (u : Code n M) (i : Fin n) := qp u.1 u.2 i - qp u.2 u.1 i
def qZ (u : Code n M) (i : Fin n) := sub (qq u.1 u.2 i) (qq u.2 u.1 i)
def qA (u : Code n M) : ℚ := ∑ i, 1/(n:ℚ) * (qe u.1 u.2 i + qe u.2 u.1 i)
def qB (u : Code n M) : ℚ := ∑ i, 1/(n:ℚ) * (qp u.1 u.2 i + qp u.2 u.1 i)

def qP (q : ℚ) := mul (const (16/21)) (rad (rad (const (max q 0 ^ 7))))
def ql (i : Fin n) := (i.val:ℚ) / n
def qr (i : Fin n) := ((i.val:ℚ)+1) / n
def qW (i j : Fin n) := add (sub (sub (qP (qr i - ql j)) (qP (qr i - qr j)))
    (qP (ql i - ql j))) (qP (ql i - qr j))
def qJ (u : Code n M) := sum (fun i => sum (fun j =>
  mul (mul (qW i j) (const (qX u i))) (qZ u j)))

/-- Rationalization uses sqrt(T)/T, with the total division convention at T=0. -/
def qValue (u : Code n M) : Eval :=
  if Valid u then
    let T := qA u * qB u
    peak (const 0) (mul (mul (qJ u) (const (-1/(2*T)))) (rad (const T)))
  else const 0

/-- A rational maximum with a streaming enumerator and an exact single-cell shortcut. -/
def algorithm (n M : ℕ) : Eval := fun p =>
  if n = 1 then 0 else (Scan.codes n M).run (fun u => qValue u p) 0

theorem qValue_nn (u : Code n M) (p : ℕ) : 0 ≤ qValue u p := by
  unfold qValue
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem one_cell (u : Code 1 M) (p : ℕ) : qValue u p = 0 := by
  have hx (i : Fin 1) : qX u i = 0 := by
    simp [qX,qp,Finset.univ_unique,Subsingleton.elim i (0:Fin 1),mul_comm]
  have hj : ∀ k, qJ u k = 0 := by simp [qJ,sum,mul,const,hx]
  unfold qValue
  split
  · simp [peak,mul,hj,const]
  · rfl

theorem algorithm_eq (n M : ℕ) :
    algorithm n M = largest (fun u : Code n M => qValue u) := by
  ext p
  rw [algorithm, largest]
  split
  next he =>
    subst n
    simp [one_cell]
  next => exact Scan.maximum _ _ (fun u => qValue_nn u p)

noncomputable section
theorem qt_eq (M : ℕ) : (qt M:ℝ) = tick M := by simp [qt,tick]

theorem time_eq (a : SideCode n M) (i : Fin n) : (qtme a i:ℝ) = (side a a i).d := by
  simp [qtme,qt_eq,side,time]

theorem qp_eq (a b : SideCode n M) (i : Fin n) : (qp a b i:ℝ) = (side a b i).p := by
  rw [side_p]
  simp [qp,qc,qt_eq,quota,total]

theorem qe_eq (a b : SideCode n M) (i : Fin n) : (qe a b i:ℝ) = (side a b i).e := by
  rw [qe,Rat.cast_div,Rat.cast_pow,qp_eq,time_eq,Side.p_sq,
    show (side a a i).d = (side a b i).d from rfl,mul_div_cancel_left₀ _ (show 0 < (side a b i).d from time_pos _ _).ne']

theorem qq_good (a b : SideCode n M) (i : Fin n) : Good (qq a b i) (side a b i).q := by
  have h := (good_const (qtme a i * qp a b i)).rad
  rw [Rat.cast_mul,time_eq,qp_eq,show (side a a i).d = (side a b i).d from rfl,
    ← Side.q_sq,Real.sqrt_sq (Side.qn _)] at h
  exact h

theorem qA_eq (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    (qA u:ℝ) = (equal n hn).A (book u hu) := by
  simp only [qA,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,
    Rat.cast_add,qe_eq,Tiles.A,length_equal,book,Mix.a]
theorem qB_eq (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    (qB u:ℝ) = (equal n hn).B (book u hu) := by
  simp only [qB,Rat.cast_sum,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,
    Rat.cast_add,qp_eq,Tiles.B,length_equal,book,Mix.b]

theorem qP_good (q : ℚ) : Good (qP q) (P q) := by
  have hh := (good_const (16/21)).mul (good_const (max q 0 ^ 7)).rad.rad
  push_cast at hh
  have h0 : 0 ≤ max (q:ℝ) 0 := le_max_right _ _
  have he : Real.sqrt (Real.sqrt (max (q:ℝ) 0 ^ 7)) = (max (q:ℝ) 0) ^ (7/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow, ← Real.rpow_mul (pow_nonneg h0 _),
        ← Real.rpow_natCast_mul h0]
    norm_num
  rw [he] at hh
  exact hh

theorem qW_good (hn : 0 < n) (i j : Fin n) :
    Good (qW i j) (W ((equal n hn).cell i) ((equal n hn).cell j)) := by
  have hl (k : Fin n) : (ql k:ℝ) = ((equal n hn).cell k).a := by
    simp [ql,equal,Tiles.uniform,Tiles.chain,unit,Cell.len,div_eq_mul_inv]
  have hr (k : Fin n) : (qr k:ℝ) = ((equal n hn).cell k).b := by
    simp [qr,equal,Tiles.uniform,Tiles.chain,unit,Cell.len,div_eq_mul_inv]
  have hh := (((qP_good (qr i - ql j)).sub (qP_good (qr i - qr j))).sub
    (qP_good (ql i - ql j))).add (qP_good (ql i - qr j))
  simp only [Rat.cast_sub,hl,hr] at hh
  exact hh

theorem qJ_good (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    Good (qJ u) ((equal n hn).J (book u hu)) := by
  apply Good.sum
  intro i
  apply Good.sum
  intro j
  have hh := good_const (qX u i)
  rw [qX,Rat.cast_sub,qp_eq,qp_eq] at hh
  exact ((qW_good hn i j).mul hh).mul ((qq_good _ _ _).sub (qq_good _ _ _))

theorem rationalize (x a b : ℝ) (ha : 0 ≤ a) :
    x * (-1/(2*(a*b))) * Real.sqrt (a*b) = -x/(2*Real.sqrt a*Real.sqrt b) := by
  rw [mul_assoc 2,← Real.sqrt_mul ha]
  by_cases h : Real.sqrt (a*b) = 0
  · simp [h]
  have hpos : 0 < a*b := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h))
  field_simp
  rw [Real.sq_sqrt hpos.le,mul_div_cancel_right₀ _ hpos.ne']

theorem qValue_good (hn : 0 < n) (u : Code n M) : Good (qValue u) (value hn u) := by
  by_cases hu : Valid u
  · have hh := (good_const 0).peak
      (((qJ_good hn u hu).mul (good_const (-1/(2*(qA u*qB u))))).mul
        (good_const (qA u*qB u)).rad)
    push_cast at hh
    rw [qA_eq hn u hu,qB_eq hn u hu,rationalize _ _ _ (Tiles.A_nn _ _)] at hh
    rw [qValue,if_pos hu,value,dif_pos hu]
    exact hh
  · rw [qValue,if_neg hu,value,dif_neg hu]
    simpa only [Rat.cast_zero] using good_const 0

theorem algorithm_good (n M : ℕ) (hn : 0 < n) :
    Good (algorithm n M) (table n M hn) := by
  rw [algorithm_eq]
  exact Good.largest (fun u => qValue_good hn u)

end
end Impact.Numeric
