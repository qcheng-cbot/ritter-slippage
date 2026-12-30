import Impact.Fast.Weights
import Impact.Fast.Prune
/-! Bound the effect of merging two prefixes, for every possible suffix.
Prefix values are actual real quantities. Rational keys enter separately. -/
noncomputable section
open Set
namespace Impact.Fast

variable {k : ℕ}

theorem sum_bound {ι : Type} [Fintype ι] {x : ι → ℝ} {L : ℝ}
    (h : ∀ i, |x i| ≤ L) : |∑ i, x i| ≤ Fintype.card ι * L := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem index_bound {x : Index k → ℝ} {L : ℝ}
    (h : ∀ i, |x i| ≤ L) : |∑ i, x i| ≤ N k * L := by
  simpa only [Fintype.card_fin] using sum_bound h

abbrev Signal (k : ℕ) := Index k → ℝ

def early (p : ℕ) (x : Signal k) : Signal k :=
  fun i => if i.val < p then x i else 0
def late (p : ℕ) (x : Signal k) : Signal k :=
  fun i => if i.val < p then 0 else x i

def flow (x z : Signal k) := ∑ i, ∑ j, matrix i j * x i * z j
def moment (p : ℕ) (z : Signal k) (b : Basis k) :=
  ∑ j, (pastDiff p j b:ℝ) * early p z j
def response (p : ℕ) (x : Signal k) (b : Basis k) :=
  ∑ i, futureDiff p i b * late p x i
def predicted (p : ℕ) (x z : Signal k) :=
  ∑ b, response p x b * moment p z b

theorem early_le {x : Signal k} {a : ℝ} (h : ∀ i, |x i| ≤ a) (p : ℕ) (i : Index k) :
    |early p x i| ≤ a := by
  unfold early
  split
  · exact h _
  · rw [abs_zero]; exact (abs_nonneg _).trans (h i)

theorem late_le {x : Signal k} {a : ℝ} (h : ∀ i, |x i| ≤ a) (p : ℕ) (i : Index k) :
    |late p x i| ≤ a := by
  unfold late
  split
  · rw [abs_zero]; exact (abs_nonneg _).trans (h i)
  · exact h _

theorem response_le {x : Signal k} (hx : ∀ i, |x i| ≤ 1) (p : ℕ) (b : Basis k) :
    |response p x b| ≤ N k * (36:ℝ) := by
  apply index_bound
  intro i
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (late_le hx p i)).trans (future_bound _ _ _)

theorem moment_le {z : Signal k} (hz : ∀ i, |z i| ≤ 1) (p : ℕ) (b : Basis k) :
    |moment p z b| ≤ N k * (2:ℝ) := by
  apply index_bound
  intro j
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (early_le hz p j)).trans (past_bound _ _ _)

theorem flow_le {x z : Signal k} (hx : ∀ i, |x i| ≤ 1) (hz : ∀ i, |z i| ≤ 1) :
    |flow x z| ≤ (N k:ℝ)^2 := by
  rw [sq]
  apply index_bound
  intro i
  refine (index_bound (L:=1) ?_).trans (by rw [mul_one])
  intro j
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hz j)).trans
    ((mul_le_of_le_one_right (by positivity) (hx i)).trans (matrix_le _ _))

theorem predicted_eq (x z : Signal k) (p : ℕ) :
    predicted p x z =
      ∑ i, ∑ j, (∑ b, futureDiff p i b * (pastDiff p j b:ℝ)) *
        late p x i * early p z j := by
  simp only [predicted,response,moment,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem future_error {x z : Signal k} (hx : ∀ i, |x i| ≤ 1)
    (hz : ∀ i, |z i| ≤ 1) (p : ℕ) :
    |flow (late p x) (early p z) - predicted p x z| ≤
      (N k:ℝ)*(N k*(288/(D k:ℝ))) := by
  rw [predicted_eq]
  simp only [flow,← Finset.sum_sub_distrib,← sub_mul]
  apply index_bound
  intro i
  apply index_bound
  intro j
  have hp : 0 ≤ 288/(D k:ℝ) := by positivity
  by_cases hi : p ≤ i.val
  · by_cases hj : j.val < p
    · rw [abs_mul,abs_mul]
      apply le_trans (mul_le_of_le_one_right (by positivity) (early_le hz p j))
      apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (late_le hx p i))
      exact matrix_approx hi hj
    · rw [show early p z j = 0 from if_neg hj,mul_zero,abs_zero]
      exact hp
  · rw [show late p x i = 0 from if_pos (not_le.mp hi),mul_zero,zero_mul,abs_zero]
    exact hp

end Impact.Fast
