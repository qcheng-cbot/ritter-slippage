import Impact.Normalize
/-!
A finite maximum, with four integers between 0 and M per cell. Every
entry is an algebraic number given by arithmetic and square/fourth roots.
Cross-multiplication by the opposite total keeps volume balance exact.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Net
variable {n M : ℕ}

abbrev SideCode (n M : ℕ) := (Fin n → Fin (M+1)) × (Fin n → Fin (M+1))
abbrev Code (n M : ℕ) := SideCode n M × SideCode n M

def tick (M : ℕ) := 1 / ((M:ℝ) + 2)
theorem tick_pos (M : ℕ) : 0 < tick M := by unfold tick; positivity

def quota (a : SideCode n M) (i : Fin n) : ℝ := ((a.1 i).val:ℝ) * tick M
def time (a : SideCode n M) (i : Fin n) : ℝ := (((a.2 i).val:ℝ)+1) * tick M
def total (a : SideCode n M) := ∑ i, quota a i

theorem quota_nn (a : SideCode n M) (i : Fin n) : 0 ≤ quota a i :=
  mul_nonneg (by positivity) (tick_pos _).le
theorem total_nn (a : SideCode n M) : 0 ≤ total a :=
  Finset.sum_nonneg fun i _ => quota_nn _ i
theorem time_pos (a : SideCode n M) (i : Fin n) : 0 < time a i :=
  mul_pos (by positivity) (tick_pos _)

def side (a b : SideCode n M) (i : Fin n) : Side :=
  ⟨time a i,Real.sqrt (quota a i * total b / time a i), (time_pos _ _).le,Real.sqrt_nonneg _⟩

theorem side_p (a b : SideCode n M) (i : Fin n) :
    (side a b i).p = quota a i * total b := by
  unfold side Side.p
  dsimp only
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (quota_nn _ _) (total_nn _)) (time_pos _ _).le),
    mul_div_cancel₀ _ (time_pos _ _).ne']

def Valid (u : Code n M) := ∀ i, (u.1.2 i).val + (u.2.2 i).val ≤ M

instance (u : Code n M) : Decidable (Valid u) := by unfold Valid; infer_instance

def book (u : Code n M) (hu : Valid u) (i : Fin n) : Mix where
  buy := side u.1 u.2 i
  sell := side u.2 u.1 i
  space := by
    change time u.1 i + time u.2 i ≤ 1
    rw [time,time,← add_mul,tick,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    have hh : ((u.1.2 i).val:ℝ) + (u.2.2 i).val ≤ M := by exact_mod_cast hu i
    linarith

theorem book_balanced (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    (equal n hn).Balanced (book u hu) := by
  rw [balance_equal]
  simp only [book,side_p,← Finset.sum_mul,total]
  exact mul_comm _ _

def value (hn : 0 < n) (u : Code n M) :=
  if hu : Valid u then (equal n hn).price (book u hu) else 0

def table (n M : ℕ) (hn : 0 < n) :=
  Finset.univ.sup' Finset.univ_nonempty (fun u : Code n M => value hn u)

theorem price_le_table (hn : 0 < n) (u : Code n M) (hu : Valid u) :
    (equal n hn).price (book u hu) ≤ table n M hn := by
  have hh := Finset.le_sup' (value hn) (Finset.mem_univ u)
  rw [value,dif_pos hu] at hh
  exact hh

theorem table_nn (n M : ℕ) (hn : 0 < n) : 0 ≤ table n M hn := by
  obtain ⟨u,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u : Code n M => value hn u)
  rw [table,h,value]
  split
  · exact Tiles.price_nn _ _
  · exact le_rfl

theorem table_le (n M : ℕ) (hn : 0 < n) : table n M hn ≤ threshold := by
  apply Finset.sup'_le
  intro u _
  unfold value
  split
  next hu => exact (equal n hn).price_lower _ (book_balanced hn u hu)
  next => exact threshold_nn

end Net
end Impact
