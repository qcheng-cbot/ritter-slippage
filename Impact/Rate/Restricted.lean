import Impact.Rate.Playback
/-! A nonnegative restricted fee exists for every strategy class between
the continuous and finite-energy classes. At that fee the class is safe. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

abbrev Class := (ℝ → ℝ) → Prop

structure Range (P : Class) : Prop where
  lower : ∀ v, Round v → P v
  upper : ∀ v, P v → FiniteRate.trips v

def allowed (P : Class) (M : ℕ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ v, P v → Bins.Blocks v M →
    0 ≤ triangle v + s*(Ritter.A v+Ritter.B v)

def fee (P : Class) (M : ℕ) := sInf {s | allowed P M s}

variable {P Q : Class} {M n : ℕ} {s c : ℝ}

theorem continuous_range : Range Ritter.trip :=
  ⟨fun v h => ⟨h.1.continuousOn,(unit.mass_eq v).symm.trans h.2⟩,
    fun _ h => ⟨FiniteRate.of_cont h.1,h.2⟩⟩

theorem finite_range : Range FiniteRate.trips :=
  ⟨fun v h => continuous_range.upper v (continuous_range.lower v h),fun _ => id⟩

theorem fee_le (hs : allowed P M s) : fee P M ≤ s :=
  csInf_le (show BddBelow {t | allowed P M t} from ⟨0,fun _ ht => ht.1⟩) hs

theorem Range.le_fee (h : Range P) (hs : ∀ t, allowed P M t → s ≤ t) : s ≤ fee P M :=
  le_csInf (show {t | allowed P M t}.Nonempty from
    ⟨threshold,threshold_nn,fun v hv _ => FiniteRate.safe le_rfl (h.upper v hv)⟩) hs

theorem Range.nn (h : Range P) (M : ℕ) : 0 ≤ fee P M := h.le_fee fun _ hs => hs.1

theorem Range.at_fee (h : Range P) (M : ℕ) : allowed P M (fee P M) := by
  refine ⟨h.nn M,fun v hv hB => ?_⟩
  have ht := h.upper v hv
  have hn : 0 ≤ Ritter.A v + Ritter.B v := by
    rw [FiniteRate.A_energy,FiniteRate.B_size]
    exact expense_nn v
  rcases hn.eq_or_lt with hz|hp
  · have he := FiniteRate.safe (s:=threshold) le_rfl ht
    rw [←hz,mul_zero] at he ⊢
    exact he
  have he : -triangle v/(Ritter.A v+Ritter.B v) ≤ fee P M :=
    h.le_fee fun t hh => (div_le_iff₀ hp).mpr (by linarith only [hh.2 v hv hB])
  linarith only [(div_le_iff₀ hp).mp he]

theorem Range.safe (h : Range P) (M : ℕ) (s : ℝ) :
    allowed P M s ↔ fee P M ≤ s := by
  refine ⟨fee_le,fun he => ⟨(h.nn M).trans he,fun v hv hB => ?_⟩⟩
  have hn : 0 ≤ Ritter.A v+Ritter.B v := by
    rw [FiniteRate.A_energy,FiniteRate.B_size]
    exact expense_nn v
  exact ((h.at_fee M).2 _ hv hB).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right he hn) _)

theorem fee_mono (h : Range Q) (hle : ∀ v, P v → Q v) (M : ℕ) :
    fee P M ≤ fee Q M :=
  fee_le ⟨h.nn M,fun v hv => (h.at_fee M).2 v (hle v hv)⟩

theorem lower_bound (h : Range P) (hc : GapBound c) (hM : 0 < M) :
    c/power M ≤ threshold - fee P M := by
  have he : fee P M ≤ threshold-c/power M :=
    fee_le ⟨hc.nonneg hM,fun v hv hB => hc.safe hM hB (h.upper v hv)⟩
  linarith only [he]

end Impact.Rate

