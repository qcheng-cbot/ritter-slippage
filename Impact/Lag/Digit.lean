import Impact.Checker

/-! Exact extraction of a causal bilinear form with a lag-dependent
weight from the middle digit of a product of three natural numbers. -/
namespace Impact.Lag
open Finset

private theorem one_term (B n x k : ℕ) (hb : 0 < B) :
    ∃ l h : ℕ, x * B^k = l + B^n * ((if k = n then x else 0) + B*h) ∧
      B * l ≤ B^n * x := by
  rcases lt_trichotomy k n with hk|rfl|hk
  · refine ⟨x*B^k,0,by simp [hk.ne],?_⟩
    have hh : B^(k+1) ≤ B^n := Nat.pow_le_pow_right hb hk
    rw [pow_succ] at hh
    rw [show B*(x*B^k) = B^k*B*x by ring]
    exact Nat.mul_le_mul_right x hh
  · exact ⟨0,0,by simp [mul_comm],by simp⟩
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ k from hk)
    refine ⟨0,x*B^m,?_,by simp⟩
    rw [if_neg hk.ne',hm,pow_add,pow_succ]
    ring

theorem digit {ι : Type} [Fintype ι] (B n : ℕ) (x k : ι → ℕ)
    (hs : ∑ i, x i < B) :
    ((∑ i, x i * B^(k i)) / B^n) % B = ∑ i, if k i = n then x i else 0 := by
  have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hs
  have hp : 0 < B^n := pow_pos hb _
  choose l h hd hl using fun i => one_term B n (x i) (k i) hb
  have hg : ∑ i, l i < B^n := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    rw [mul_comm B (B^n),mul_sum]
    exact lt_of_le_of_lt (sum_le_sum (fun i _ => hl i))
      (by rw [← mul_sum];exact Nat.mul_lt_mul_of_pos_left hs hp)
  have hm : (∑ i, if k i = n then x i else 0) < B :=
    lt_of_le_of_lt (sum_le_sum fun i _ => by split <;> simp) hs
  simp_rw [hd]
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,
    Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hg,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]

variable {n : ℕ}
def lag (w : Fin n → ℕ) (i j : Fin n) : ℕ :=
  if j.val ≤ i.val then w ⟨i.val-j.val,by omega⟩ else 0

def read (b n X Z H : ℕ) : ℕ := ((X * Z * H) >>> (b*(n-1))) % (2^b)

theorem read_eq (b : ℕ) (x z w : Fin n → ℕ)
    (hs : (∑ i, x i) * (∑ j, z j) * (∑ k, w k) < 2^b) :
    read b n (∑ i, x i * (2^b)^(n-1-i.val))
      (∑ j, z j * (2^b)^j.val) (∑ k, w k * (2^b)^k.val) =
      ∑ i, ∑ j, x i * z j * lag w i j := by
  let f := fun u : Fin n × Fin n × Fin n => x u.1 * z u.2.1 * w u.2.2
  let d := fun u : Fin n × Fin n × Fin n => n-1-u.1.val + u.2.1.val + u.2.2.val
  have h : ∑ u, f u < 2^b := by
    rw [sum_mul_sum,sum_mul] at hs
    simpa only [f,Fintype.sum_prod_type,sum_mul_sum] using hs
  have he := digit _ (n-1) f d h
  rw [read,Nat.shiftRight_eq_div_pow,pow_mul]
  refine (congrArg (fun t : ℕ => (t / (2^b)^(n-1)) % (2^b)) ?_).trans
    (he.trans ?_)
  · rw [sum_mul_sum,sum_mul]
    simp only [f,d,Fintype.sum_prod_type,sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [pow_add,pow_add]
    ring
  · simp only [f,d,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hh : j.val ≤ i.val
    · let m : Fin n := ⟨i.val-j.val,by omega⟩
      have heq (k : Fin n) :
          n - 1 - i.val + j.val + k.val = n-1 ↔ k = m := by
        rw [Fin.ext_iff];dsimp [m];omega
      simp only [heq,lag,if_pos hh]
      exact (sum_ite_eq' _ m (fun k => x i*z j*w k)).trans (if_pos (mem_univ _))
    · have hf (k : Fin n) : n - 1 - i.val + j.val + k.val ≠ n - 1 := by omega
      simp [hf,lag,hh]
end Impact.Lag
