import Impact.Fast.Taylor
/-! Partition past endpoints by distance from a cut. Within one dyadic
band the polynomial is evaluated at a number in [0,1/2]. -/
namespace Impact.Fast

def N (k : ℕ) := 16^k
def levels (k : ℕ) := 4*k+2
def degree (k : ℕ) := 32*(k+1)
def D (k : ℕ) := 2^(degree k)
abbrev Basis (k : ℕ) := Fin (levels k) × Fin (degree k + 1)

theorem N_pos (k : ℕ) : 0 < N k := by unfold N; positivity
theorem D_pos (k : ℕ) : 0 < D k := by unfold D; positivity
theorem pow2 (k : ℕ) : 2^(4*k) = N k := by rw [pow_mul];rfl

theorem dimensions (k : ℕ) : Fintype.card (Basis k) ≤ 200*N k := by
  simp only [Basis,Fintype.card_prod,Fintype.card_fin,levels,degree]
  have ha : k+1 ≤ 2^k := Nat.lt_pow_self (by decide)
  have hb : (k+1)^2 ≤ N k := by
    calc
      _ ≤ (2^k)^2 := Nat.pow_le_pow_left ha 2
      _ = 4^k := by rw [← pow_mul,mul_comm,pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_left (by decide : 4 ≤ 16) k
  nlinarith

namespace Band

def level (d : ℕ) := if d = 0 then 0 else Nat.clog 2 d + 1
def anchor (l : ℕ) := if l = 0 then 0 else 2^(l-1)
def rel (d : ℕ) : ℚ :=
  let a : ℚ := anchor (level d)
  (a-d)/a

theorem fits {d k : ℕ} (hd : d ≤ N k) : level d < levels k := by
  have hh := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (hd.trans_eq (pow2 k).symm)
  unfold level levels
  split <;> omega

theorem clipped {k : ℕ} (l : Fin (levels k)) : anchor l.val ≤ N k := by
  have hh : l.val - 1 ≤ 4*k := by have h := l.isLt; unfold levels at h; omega
  unfold anchor
  split
  · exact Nat.zero_le _
  · exact (Nat.pow_le_pow_right (by decide) hh).trans_eq (pow2 k)

theorem size (d : ℕ) : d ≤ anchor (level d) ∧ anchor (level d) ≤ 2*d := by
  by_cases h : d = 0
  · simp [h,level,anchor]
  simp only [level,if_neg h,anchor,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  by_cases h' : d = 1
  · subst d
    have hc : Nat.clog 2 1 = 0 := by simp
    rw [hc]
    decide
  have hp : 1 < d := by omega
  have hc := Nat.clog_pos (by decide : 1 < 2) hp
  calc
    _ = 2 * 2 ^ (Nat.clog 2 d).pred := by rw [← pow_succ',show (Nat.clog 2 d).pred+1 = Nat.clog 2 d from Nat.succ_pred_eq_of_pos hc]
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_pred_clog_lt_self (by decide) hp).le

theorem rel_range (d : ℕ) : rel d ∈ Set.Icc (0:ℚ) (1/2) := by
  by_cases h : d = 0
  · subst d;norm_num [rel,level,anchor]
  have ha : (d:ℚ) ≤ anchor (level d) := by exact_mod_cast (size d).1
  have hb : (anchor (level d):ℚ) ≤ 2*d := by exact_mod_cast (size d).2
  have hp : (0:ℚ) < anchor (level d) := lt_of_lt_of_le (by positivity) ha
  exact ⟨div_nonneg (sub_nonneg.mpr ha) hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem real_rel (d : ℕ) : (rel d:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := by
  have ht := rel_range d
  exact ⟨by exact_mod_cast ht.1, by simpa using (Rat.cast_le (K:=ℝ)).2 ht.2⟩

theorem relation (d : ℕ) :
    (anchor (level d):ℝ) * (rel d:ℝ) = (anchor (level d):ℝ) - d := by
  by_cases h : d = 0
  · simp [h,level,anchor]
  have hp : 0 < anchor (level d) := lt_of_lt_of_le (Nat.pos_of_ne_zero h) (size d).1
  simp only [rel,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast]
  rw [mul_div_cancel₀ _ (by positivity)]

end Band
end Impact.Fast
