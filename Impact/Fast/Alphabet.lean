import Impact.Fast.Stability
/-! Four digits per cell, exact running counts and the validity bit. -/
namespace Impact.Fast
open Net DP
variable {n k M : ℕ}

abbrev Digit (M : ℕ) := Fin (M+1)
abbrev Pair (M : ℕ) := Digit M × Digit M
abbrev Letter (M : ℕ) := Pair M × Pair M
abbrev State (k M : ℕ) := Input k (Letter M)

def pairs (M : ℕ) : List (Pair M) := List.finRange (M+1) ×ˢ List.finRange (M+1)
def alphabet (M : ℕ) := pairs M ×ˢ pairs M

theorem every_pair (g : Pair M) : g ∈ pairs M :=
  List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩

theorem every_letter (a : Letter M) : a ∈ alphabet M :=
  List.mem_product.mpr ⟨every_pair _,every_pair _⟩

theorem pairs_size (M : ℕ) : (pairs M).length = (M+1)^2 := by
  simp only [pairs,List.length_product,List.length_finRange,sq]

theorem letters_size (M : ℕ) : (alphabet M).length = (M+1)^4 := by
  rw [alphabet,List.length_product,pairs_size];ring

def encode (u : Word n (Letter M)) : Code n M :=
  ((fun i => (u i).1.1, fun i => (u i).1.2),fun i => (u i).2.1,fun i => (u i).2.2)

def word (u : Code n M) : Word n (Letter M) :=
  fun i => ((u.1.1 i,u.1.2 i),u.2.1 i,u.2.2 i)

theorem encode_word (u : Code n M) : encode (word u) = u := rfl

def tally (p : ℕ) (a : Fin n → Digit M) : Fin (n*M+1) :=
  ⟨∑ i, if i.val < p then (a i).val else 0, Nat.lt_succ_of_le (by
    calc
      _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum (fun i _ => by
        split
        · exact Nat.le_of_lt_succ (a i).isLt
        · exact Nat.zero_le _)
      _ = n*M := by simp)⟩

def ok (p : ℕ) (u : Word n (Letter M)) : Bool :=
  decide (∀ i, i.val < p → (u i).1.2.val + (u i).2.2.val ≤ M)

abbrev Tag (n M : ℕ) := Bool × Fin (n*M+1) × Fin (n*M+1)

def stats (p : ℕ) (u : Word n (Letter M)) : Tag n M :=
  (ok p u,tally p (fun i => (u i).1.1),tally p (fun i => (u i).2.1))

def label (u : Word n (Letter M)) := stats n u

theorem tally_full (a : Fin n → Digit M) :
    (tally n a).val = ∑ i, (a i).val := by
  change (∑ i : Fin n, if i.val < n then (a i).val else 0) = _
  apply Finset.sum_congr rfl
  intro i _
  exact if_pos i.isLt

theorem label_valid (u : Word n (Letter M)) : (label u).1 = true ↔ Valid (encode u) := by
  rw [label,stats,ok,decide_eq_true_eq]
  exact ⟨fun h i => h i i.isLt,fun h i _ => h i⟩

theorem count_splice (p : ℕ) (u v w : Word n (Letter M)) (f : Letter M → Digit M)
    (h : tally p (fun i => f (u i)) = tally p (fun i => f (v i))) :
    tally n (fun i => f (splice p u w i)) = tally n (fun i => f (splice p v w i)) := by
  have hs (x : Word n (Letter M)) :
      (tally n (fun i => f (splice p x w i))).val =
        (tally p (fun i => f (x i))).val + ∑ i, if i.val < p then 0 else (f (w i)).val := by
    rw [tally_full]
    simp only [tally,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < p <;> simp [splice,hi]
  apply Fin.ext
  rw [hs,hs,h]

theorem valid_splice (p : ℕ) (u w : Word n (Letter M)) :
    ok n (splice p u w) = true ↔ ok p u = true ∧
      ∀ i, p ≤ i.val → (w i).1.2.val + (w i).2.2.val ≤ M := by
  simp only [ok,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [splice,hi] using h i i.isLt,
      fun i hi => by simpa [splice,not_lt.mpr hi] using h i i.isLt⟩
  · rintro ⟨hu,hw⟩ i _
    by_cases hi : i.val < p
    · simpa [splice,hi] using hu i hi
    · simpa [splice,hi] using hw i (le_of_not_gt hi)

theorem stats_stable (p : ℕ) (u v w : Word n (Letter M)) (h : stats p u = stats p v) :
    label (splice p u w) = label (splice p v w) := by
  simp only [stats,Prod.mk.injEq] at h
  simp only [label,stats,Prod.mk.injEq]
  refine ⟨?_,count_splice p u v w (fun a => a.1.1) h.2.1,
    count_splice p u v w (fun a => a.2.1) h.2.2⟩
  apply Bool.eq_iff_iff.mpr
  rw [valid_splice,valid_splice,h.1]

end Impact.Fast
