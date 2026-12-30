import Impact.Bins.Fees
/-! Finite chronologically ordered one-sided blocks include rates
that pause, vary in size, or are modified on any null set. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

def Blocks (v : ℝ → ℝ) (M : ℕ) : Prop :=
  ∃ (S : Set ℝ) (b : ℝ → Fin M), (∀ᵐ t ∂μ, t ∈ S) ∧ MonotoneOn b S ∧
    ∀ t ∈ S, ∀ u ∈ S, b t = b u → 0 ≤ v t*v u

theorem Blocks.missing {v : ℝ → ℝ} {M : ℕ} (h : Blocks v M) :
    ¬Patterns v (M+1) := by
  obtain ⟨S,b,hS,hm,hs⟩ := h
  intro hh
  let f (i : Fin (M+1)) := decide (Even i.val)
  obtain ⟨t,ht,hd⟩ := hh S hS f
  have he (i : Fin (M+1)) : if Even i.val then 0 < v (t i) else v (t i) < 0 := by
    simpa only [f,decide_eq_true_eq] using (hd i).2.2
  have hi : StrictMono (fun i => b (t i)) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hx := hm (hd i.castSucc).2.1 (hd i.succ).2.1 (ht i.castSucc_lt_succ).le
    apply lt_of_le_of_ne hx
    intro hz
    have hk := hs _ (hd i.castSucc).2.1 _ (hd i.succ).2.1 hz
    have hp := he i.castSucc
    have hq := he i.succ
    rw [Fin.val_succ] at hq
    change if Even i.val then 0 < v (t i.castSucc) else v (t i.castSucc) < 0 at hp
    by_cases h' : Even i.val
    · rw [if_pos h'] at hp
      rw [if_neg (mt Nat.even_add_one.mp (not_not.mpr h'))] at hq
      exact hk.not_gt (mul_neg_of_pos_of_neg hp hq)
    rw [if_neg h'] at hp
    rw [if_pos (Nat.even_add_one.mpr h')] at hq
    exact hk.not_gt (mul_neg_of_neg_of_pos hp hq)
  have hn := Fintype.card_le_of_injective _ hi.injective
  simp at hn

end Impact.Bins

