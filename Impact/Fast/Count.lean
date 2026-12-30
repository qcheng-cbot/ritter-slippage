import Impact.Fast.Search
/-! Count every extension before representatives are chosen. This is
a bound on the number of candidate words, not a benchmark of time. -/
namespace Impact.Fast
open Net
variable {k M : ℕ}

def cells (k M : ℕ) := 2*(rangeBound k (Fees.allowance M)+2)*D k+1
def rank (k : ℕ) := levels k * (degree k + 1)

def cap (k M : ℕ) := 2 * (N k * M + 1)^2 * (cells k M)^(2 + rank k)

theorem card_record (k M : ℕ) : Fintype.card (Record k M) = cap k M := by
  simp only [Record,Tag,Key,Box,Bin,Basis,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,cap,rank,cells,pow_add,sq]
  ring

theorem retained (k p : ℕ) (g : Pair M) :
    (stage k g p).length ≤ cap k M :=
  (DP.count _ _ (record k g) p).trans_eq (card_record _ _)

theorem transitions (k p : ℕ) (g : Pair M) :
    (DP.expand (alphabet M) p (stage k g p)).length ≤ cap k M * (M+1)^4 := by
  refine (DP.candidates _ _ (record k g) p).trans_eq ?_
  rw [letters_size, card_record]

theorem final_count (k M : ℕ) :
    (finalists k M).length ≤ (M+1)^2 * cap k M := by
  rw [finalists,List.length_flatMap]
  have h (xs : List (Pair M)) :
      (xs.map (fun g => (stage k g (N k)).length)).sum ≤ xs.length * cap k M := by
    induction xs with
    | nil => simp
    | cons g xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (xs.length * _)]
      exact Nat.add_le_add (retained _ _ g) ih
  exact (h _).trans_eq (by rw [pairs_size])

noncomputable section

def work (k M : ℕ) :=
  ∑ p : Index k, ∑ g : Pair M, (DP.expand (alphabet M) p.val (stage k g p.val)).length

def budget (k M : ℕ) := N k * (M+1)^6 * cap k M

theorem work_bound (k M : ℕ) : work k M ≤ budget k M := by
  refine (Finset.sum_le_sum (fun p _ => Finset.sum_le_sum
    (fun g _ => transitions k (Fin.val (p : Index k)) (g : Pair M)))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Index,Pair,Digit,Fintype.card_prod,
    Fintype.card_fin,smul_eq_mul,budget]
  exact le_of_eq (by ring)

theorem scale (k : ℕ) : D k = 2^32 * (N k)^8 := by
  rw [D,degree,show 32*(k+1) = 32 + (4*k)*8 by ring,pow_add,pow_mul,pow2]

theorem magnitudes (k : ℕ) :
    N k ≤ D k ∧ size (N k)+1 ≤ D k ∧ N k * size (N k)+1 ≤ D k ∧
    2 ≤ D k ∧ 2*(rangeBound k (Fees.allowance (size (N k)))+2)+1 ≤ D k := by
  have hn := N_pos k
  have h0 : 1 ≤ N k^8 := Nat.one_le_pow 8 (N k) hn
  have h1 : N k ≤ N k^8 := by simpa using Nat.pow_le_pow_right hn (by decide : 1 ≤ 8)
  have h2 := Nat.pow_le_pow_right hn (by decide : 2 ≤ 8)
  have h7 := Nat.pow_le_pow_right hn (by decide : 7 ≤ 8)
  rw [scale]
  simp only [rangeBound,Fees.allowance,size]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h0,h1,h2,h7]

theorem cells_le (k : ℕ) : cells k (size (N k)) ≤ D k ^ 2 := by
  obtain ⟨_,_,_,h,hc⟩ := magnitudes k
  rw [cells,sq]
  have hh := Nat.mul_le_mul_right (D k) hc
  rw [Nat.succ_mul] at hh
  omega

theorem power_budget (k : ℕ) : budget k (size (N k)) ≤ D k ^ (14 + 2*rank k) := by
  obtain ⟨hn,hm,hw,h2,_⟩ := magnitudes k
  rw [budget,cap]
  refine (Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.pow_le_pow_left hm 6))
    (Nat.mul_le_mul (Nat.mul_le_mul h2 (Nat.pow_le_pow_left hw 2))
      (Nat.pow_le_pow_left (cells_le k) (2+rank k)))).trans_eq ?_
  rw [pow_add (D k ^ 2),pow_add (D k),pow_mul]
  ring

theorem quasi_polynomial (k : ℕ) :
    work k (size (N k)) ≤ 2^(8192*(k+1)^3) := by
  refine ((work_bound _ _).trans (power_budget k)).trans ?_
  rw [D,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold rank degree levels
  nlinarith [Nat.zero_le k,sq_nonneg k]

end
end Impact.Fast
