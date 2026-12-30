import Impact.Basic

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Tiles
variable {c : Cell} {n : ℕ}

theorem cut_mono {x : ℕ → ℝ} (hx : ∀ i < n, x i < x (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hx _ (by omega)).le

def chain (c : Cell) (n : ℕ) (x : ℕ → ℝ) (l : x 0 = c.a) (r : x n = c.b)
    (hx : ∀ i < n, x i < x (i+1)) : Tiles c (Fin n) where
  cell i := ⟨x i, x (i+1), hx i i.isLt⟩
  inside i y hy := by
    rcases hy with ⟨hy, zy⟩
    exact ⟨lt_of_le_of_lt ((le_of_eq l.symm).trans
      (cut_mono hx (Nat.zero_le i.val) i.isLt.le)) hy,
      zy.trans ((cut_mono hx (Nat.succ_le_of_lt i.isLt) le_rfl).trans_eq r)⟩
  cover y hy := by
    have h : ∃ j : ℕ, y ≤ x j := ⟨n, r.symm ▸ hy.2⟩
    let j := Nat.find h
    have hj : y ≤ x j := Nat.find_spec h
    have pos : j ≠ 0 := by
      intro e
      rw [e, l] at hj
      exact hy.1.not_ge hj
    have hn : j ≤ n := Nat.find_min' h (r.symm ▸ hy.2)
    let i : Fin n := ⟨j-1, by omega⟩
    have upper : y ≤ x (i.val+1) := by
      rw [show i.val+1 = j from Nat.sub_add_cancel (by omega)]
      exact hj
    have lower : x i < y := lt_of_not_ge (Nat.find_min h (show i.val < j by dsimp [i]; omega))
    refine ⟨i, ⟨lower,upper⟩, ?_⟩
    intro k hk
    change x k.val < y ∧ y ≤ x (k.val+1) at hk
    apply Fin.ext
    rcases lt_trichotomy k.val i.val with hki|he|hik
    · exact (lower.not_ge (hk.2.trans (cut_mono hx hki i.isLt.le))).elim
    · exact he
    · exact (hk.1.not_ge (upper.trans (cut_mono hx hik k.isLt.le))).elim

def uniform (c : Cell) (n : ℕ) (hn : 0 < n) : Tiles c (Fin n) :=
  chain c n (fun k => c.a + k * (c.len / n)) (by simp)
    (by have hh : (0:ℝ) < n := by exact_mod_cast hn
        dsimp only; rw [mul_div_cancel₀ _ hh.ne', Cell.len]; ring)
    (by
      intro i _
      have hh := div_pos c.pos (show (0:ℝ) < n by exact_mod_cast hn)
      push_cast
      linarith)

theorem uniform_len (c : Cell) (hn : 0 < n) (i : Fin n) :
    ((uniform c n hn).cell i).len = c.len / n := by
  simp only [Cell.len,uniform,chain]
  push_cast
  ring

end Tiles
end Impact
