import Impact
import Impact.Lag.Edge
import Impact.Horizon.Time

/-!
One statement for the normalized question, the enlarged lower certificate,
the universal upper certificate, and the finite algorithm. All three
arguments use the same threshold. In particular no comparison between
separately defined approximations is required.
-/
open Set MeasureTheory
namespace Impact.Horizon
open Ritter

def lower : ℚ := 2459461718255046/100000000000000000
def upper : ℚ := 2484/100000
def enclosure (m : ℕ) := Accuracy.refine lower upper m

theorem bounds : (lower:ℝ) < critical ∧ critical ≤ (upper:ℝ) := by
  rw [critical_eq,lower,upper]
  push_cast
  exact ⟨lag_reserve,Sheets.upper⟩

theorem digits (m : ℕ) (hm : 0 < m) : Accuracy.Bracket (enclosure m) critical m := by
  have h := bounds
  rw [critical_eq] at h ⊢
  exact Accuracy.refine_good h.1.le h.2 hm

theorem no_search {m : ℕ} (hm : 0 < m) (hb : m ≤ 4075) :
    enclosure m = (lower,upper) := by
  unfold enclosure Accuracy.refine
  apply if_pos
  have hu : (m:ℚ) ≤ 4075 := by exact_mod_cast hb
  apply (le_div_iff₀ (by positivity : (0:ℚ) < m)).2
  unfold upper lower
  linarith only [hu]

theorem tests (s : ℝ) :
    (s < critical ↔ ∃ m : ℕ, 0 < m ∧ s < ((enclosure m).1:ℝ)) ∧
    (critical < s ↔ ∃ m : ℕ, 0 < m ∧ ((enclosure m).2:ℝ) < s) :=
  Accuracy.both digits s

theorem midpoint : |critical-2471730859127523/100000000000000000| ≤
    12269140872477/100000000000000000 := by
  have h := bounds
  unfold lower upper at h
  push_cast at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

theorem relative : |critical-247167/10000000| < (4964/1000000)*critical := by
  have h := bounds
  unfold lower upper at h
  push_cast at h
  rw [abs_lt]
  constructor <;> linarith only [h.1,h.2]

theorem xi_enclosure : 4918923436510092/100000000000000000 < sSup quotients ∧
    sSup quotients ≤ 4968/100000 := by
  have h := bounds
  unfold lower upper critical at h
  push_cast at h
  rw [xi]
  constructor <;> linarith only [h.1,h.2]

theorem exact_series :
    (∀ k : ℕ, 0 ≤ Series.term k) ∧
    HasSum (fun k => (Series.term k : ℝ)) critical ∧
    ∀ k : ℕ, let a := ((∑ i ∈ Finset.range (k+1), Series.term i : ℚ) : ℝ)
             a ≤ critical ∧ critical ≤ a + 4/(8:ℝ)^k := by
  rw [critical_eq]
  refine ⟨fun k => ?_, Series.exact_series,fun k => ?_⟩
  · exact_mod_cast Series.term_nn k
  · dsimp only
    rw [Rat.cast_sum,Series.finite_sum]
    obtain ⟨hl,hu⟩ := Series.tail k
    rw [div_pow,one_pow,← mul_div_assoc,mul_one] at hu
    constructor <;> linarith only [hl,hu]

theorem answer :
    (∀ s : ℝ, (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) →
      (∫ t in (0:ℝ)..1, v t) = 0 →
      0 ≤ (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
        (t-u) ^ (-(1:ℝ)/4) *
        (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|)) ↔
        (∑' k : ℕ, (Series.term k : ℝ)) ≤ s) ∧
    2459461718255046/100000000000000000 <
       (∑' k : ℕ, (Series.term k : ℝ)) ∧
    (∑' k : ℕ, (Series.term k : ℝ)) ≤ 2484/100000 := by
  refine ⟨fun s => ?_,?_⟩
  · simpa only [Ritter.trip,Ritter.cost,Ritter.A,Ritter.B,Ritter.critical,triangle,and_imp]
      using Ritter.exact s
  · have h := bounds
    unfold lower upper critical at h
    push_cast at h
    exact h

theorem fee_range {T κ η : ℝ} (ht : 0 < T) (hk : 0 < κ) (hη : 0 < η) (σ : ℝ) :
    values T κ η σ = Ioi (σ - (κ*T^(3/4:ℝ) * critical)^2/η) := by
  rw [critical_eq, all_prices ht hk hη σ]
  rfl

theorem high_low {T κ : ℝ} (ht : 0 < T) (hk : 0 < κ) :
    κ*T^(3/4:ℝ)*(lower:ℝ) < cutoff T κ ∧ cutoff T κ ≤ κ*T^(3/4:ℝ)*(upper:ℝ) := by
  have h := bounds
  rw [critical_eq] at h
  exact ⟨mul_lt_mul_of_pos_left h.1 (tilt_pos ht hk),mul_le_mul_of_nonneg_left h.2
    (tilt_pos ht hk).le⟩

end Impact.Horizon

