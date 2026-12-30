import Impact.Fast.Accuracy
/-!
An executable precision interface. If a pre-certified bracket already
meets the request, no enumeration takes place. For smaller tolerances
this is a computability result, with very large finite running times.
-/
namespace Impact.Accuracy

def stage (m : ℕ) := Nat.clog 8 (4*m)

def refine (L U : ℚ) (m : ℕ) : ℚ × ℚ :=
  if U-L ≤ 1/(m:ℚ) then (L,U) else
    let lo := Fast.estimate (stage m)
    (max L lo, min U (lo + 1/(m:ℚ)))

noncomputable section
def Bracket (p : ℚ × ℚ) (s : ℝ) (m : ℕ) : Prop :=
  (p.1:ℝ) ≤ s ∧ s ≤ (p.2:ℝ) ∧ p.2 - p.1 ≤ 1/(m:ℚ)

theorem stage_good (m : ℕ) (hm : 0 < m) :
    4 * (1/8:ℝ)^(stage m) ≤ 1/(m:ℝ) := by
  rw [div_pow,one_pow,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul]
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 8) (4*m)

theorem refine_good {L U : ℚ} (hl : (L:ℝ) ≤ threshold) (hu : threshold ≤ (U:ℝ))
    {m : ℕ} (hm : 0 < m) : Bracket (refine L U m) threshold m := by
  unfold refine
  split
  next h => exact ⟨hl,hu,h⟩
  next =>
    obtain ⟨ha,hb⟩ := Fast.estimate_bounds (stage m)
    simp only [Bracket,Rat.cast_max,Rat.cast_min,Rat.cast_add,Rat.cast_div,
      Rat.cast_one,Rat.cast_natCast]
    exact ⟨max_le hl ha, le_min hu (hb.trans (add_le_add_left (stage_good m hm) _)),
      by linarith only [le_max_right L (Fast.estimate (stage m)),
        min_le_right U (Fast.estimate (stage m)+1/(m:ℚ))]⟩

theorem both {f : ℕ → ℚ × ℚ} {s : ℝ} (h : ∀ m, 0 < m → Bracket (f m) s m) (a : ℝ) :
    (a < s ↔ ∃ m : ℕ, 0 < m ∧ a < ((f m).1:ℝ)) ∧
    (s < a ↔ ∃ m : ℕ, 0 < m ∧ ((f m).2:ℝ) < a) := by
  have small : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧
      ((f m).2:ℝ)-((f m).1:ℝ) < ε := by
    intro ε he
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
    refine ⟨n+1,n.succ_pos, lt_of_le_of_lt ?_ hn⟩
    have h1 := (Rat.cast_le (K:=ℝ)).2 (h _ n.succ_pos).2.2
    push_cast at h1
    exact h1
  constructor
  · constructor
    · intro h1
      obtain ⟨m,hm,h2⟩ := small _ (sub_pos.mpr h1)
      exact ⟨m,hm,by linarith only [h2,(h m hm).2.1]⟩
    · rintro ⟨m,hm,h1⟩
      exact h1.trans_le (h m hm).1
  · constructor
    · intro h1
      obtain ⟨m,hm,h2⟩ := small _ (sub_pos.mpr h1)
      exact ⟨m,hm,by linarith only [h2,(h m hm).1]⟩
    · rintro ⟨m,hm,h1⟩
      exact (h m hm).2.1.trans_lt h1

end
end Impact.Accuracy
