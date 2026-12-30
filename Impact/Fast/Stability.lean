import Impact.Fast.Summary
/-! A key match controls the real energy and impact with a common suffix. -/
noncomputable section
open Set
namespace Impact.Fast

namespace Channel.Spec
variable {α : Type} {k B : ℕ} {c : Channel α} (h : c.Spec B)
open DP

theorem split_signal (f : α → ℝ) (p : ℕ) (u w : Input k α) :
    (fun i => f (splice p u w i)) =
      early p (fun i => f (u i)) + late p (fun i => f (w i)) := by
  ext i
  by_cases hi : i.val < p <;> simp [splice,early,late,hi]

theorem split_A (c : Channel α) (p : ℕ) (u w : Input k α) :
    c.A (splice p u w) =
      (∑ i, early p (c.E u) i) + ∑ i, late p (c.E w) i := by
  have hh : c.E (splice p u w) = early p (c.E u) + late p (c.E w) :=
    split_signal (fun a => (c.e a:ℝ)) p u w
  simp only [A,hh,Pi.add_apply,Finset.sum_add_distrib]

theorem split_J (p : ℕ) (u w : Input k α) :
    h.J (splice p u w) =
      flow (early p (c.X u) + late p (c.X w)) (early p (h.Z u) + late p (h.Z w)) := by
  exact congrArg₂ flow (split_signal (fun a => (c.x a:ℝ)) p u w) (split_signal h.z p u w)

theorem stable (p : ℕ) (u v w : Input k α) (hk : c.key B p u = c.key B p v) :
    c.A (splice p u w) ≤ c.A (splice p v w) + delta k ∧
    h.J (splice p u w) ≤ h.J (splice p v w) + delta k := by
  simp only [key,Prod.mk.injEq] at hk
  constructor
  · have ha := bucket_match (D_pos k) (c.goodA p u) (c.goodA p v)
      (h.boundA p u) (h.boundA p v) hk.1
    rw [split_A,split_A]
    linarith only [(abs_le.mp ha).2,bin_budget k]
  · rw [h.split_J,h.split_J]
    refine merge (fun i => h.root (u i)) (fun i => h.root (v i)) (fun i => h.speed (w i)) ?_ ?_
    · exact bucket_match (D_pos k) (h.goodJ p u) (h.goodJ p v)
        (h.boundJ p u) (h.boundJ p v) hk.2.1
    · intro b
      exact bucket_match (D_pos k) (h.goodCache p u b) (h.goodCache p v b)
        (h.boundCache p u b) (h.boundCache p v b) (congrFun hk.2.2 b)

end Channel.Spec
end Impact.Fast
