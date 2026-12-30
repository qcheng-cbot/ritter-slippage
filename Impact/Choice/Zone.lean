import Impact.Choice.Levels
import Impact.Moving.Control
/-! On a region with no simultaneous use of both signs, a nonzero
backward field enforces rigidity of the active sign. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

open Moving Strict

def side (z : ℝ → ℝ) : ℝ → ℝ := (unit.dom ∩ {t | 0 < z t}).indicator (fun _ => 1)

variable {x z v b : ℝ → ℝ} {c R m M K L d u t s a : ℝ}

theorem side_flag (hz : Nice z) : Flag (side z) := by
  have hm : MeasurableSet (unit.dom ∩ {t | 0 < z t}) :=
    unit.meas.inter (measurableSet_lt measurable_const hz.meas)
  refine ⟨⟨(Nice.const 1).ind hm,fun t ht => indicator_of_notMem (fun hs => ht hs.1) _⟩,?_⟩
  intro t
  simp only [side,indicator];split <;> simp

theorem side_sign (ht : t ∈ unit.dom) : side z t = 1 ↔ 0 < z t := by
  by_cases hu : 0 < z t
  · rw [side,indicator_of_mem (show t ∈ unit.dom ∩ {t | 0 < z t} from ⟨ht,hu⟩)]
    exact iff_of_true rfl hu
  rw [side,indicator_of_notMem (show t ∉ unit.dom ∩ {t | 0 < z t} from fun hx => hu hx.2)]
  exact iff_of_false zero_ne_one hu

theorem signed_bill (s : ℝ) : 0 < billRate s ↔ 0 < s := by
  constructor
  · intro hs
    exact pos_of_mul_pos_left hs (abs_nonneg _)
  · intro hs;exact mul_pos hs (abs_pos.mpr hs.ne')

theorem bill_diff (hs : |s| ≤ M) (ha : |a| ≤ M) :
    |billRate s - billRate a| ≤ 2*M*|s-a| := by
  rw [show billRate s - billRate a = s*(|s|-|a|)+(s-a)*|a| by unfold billRate;ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_abs]
  have ht := mul_le_mul hs (abs_abs_sub_abs_le_abs_sub s a) (abs_nonneg _)
    ((abs_nonneg _).trans hs)
  linarith only [ht,mul_le_mul_of_nonneg_left ha (abs_nonneg (s-a))]

theorem to_Same (hv : Relax.Field M v) (hR : 0 < R) (ht : t ∈ win c R)
    (hK : 0 ≤ K) (hs : ∀ᵐ u : ℝ, u ∈ win c (2*R) → b u = b t →
      |v u-v t| ≤ K*Real.sqrt |u-t|) :
    Same b v (K+2*M/Real.sqrt R) t := by
  have hh := Real.sqrt_pos.mpr hR
  have hM := hv.nn
  filter_upwards [hs] with u hx
  intro he
  by_cases hu : u ∈ win c (2*R)
  · exact (hx hu he).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.sqrt_nonneg _))
  have hl : R ≤ |u-t| := by
    have hk := le_of_not_gt (mt win_iff.mpr hu)
    linarith only [hk,win_iff.mp ht,abs_sub_le u t c]
  refine ((abs_sub _ _).trans (add_le_add (hv.bound _) (hv.bound _))).trans ?_
  calc
    M + M = 2*M/Real.sqrt R * Real.sqrt R := by rw [div_mul_cancel₀ _ hh.ne',two_mul]
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hK) (Real.sqrt_le_sqrt hl)
      hh.le (by positivity)

def Good (x z : ℝ → ℝ) (L m t : ℝ) : Prop :=
  Wins (past z t + L) (future x t) (z t) ∧ x t = billRate (z t) ∧ m ≤ |z t|

structure Zone (x z : ℝ → ℝ) (L c R m M d : ℝ) : Prop where
  vx : Relax.Field M x
  vz : Relax.Field M z
  radius : 0 < R
  margin : 0 < d
  low : 0 < m
  high : 0 < M
  inside : ∀ t ∈ win c (2*R), d ≤ t ∧ d ≤ 1-t
  ok : ∀ᵐ t : ℝ, t ∈ win c (2*R) → Good x z L m t

def rootK (M m : ℝ) := (2*M+1)*(3*M)/(6*threshold*m^2)
def levelK (M m : ℝ) := (2*M+1)*rootK M m
def smallK (m : ℝ) := min m (m^2)

theorem smallK_pos (hm : 0 < m) : 0 < smallK m := by unfold smallK;positivity

theorem rootK_pos (hm : 0 < m) (hM : 0 < M) : 0 < rootK M m := by
  have h := Ritter.strict_pos
  unfold rootK;positivity

theorem Good.swaps (ht : Good x z L m t) (hu : Good x z L m u) : Swaps x z t u := by
  have he := ht.1.swap hu.1
  rw [add_sub_add_right_eq_sub] at he
  rw [Swaps,ht.2.1,hu.2.1];exact he

end Impact.Choice
