import Impact.Gap.Data

/-! Kronecker substitution for a whole row product.  The inputs have
nonnegative digits.  The bound on their sums protects the middle digit
both from a carry below it and from overflow in the digit itself. -/
namespace Impact.Cone
open Gap.Panels

def word (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + B * word B xs

theorem word_append (B : ℕ) (xs ys : List ℕ) :
    word B (xs ++ ys) = word B xs + B^xs.length * word B ys := by
  induction xs with
  | nil => simp [word]
  | cons x xs ih => simp only [List.cons_append,word,ih,List.length_cons,pow_succ]; ring

theorem word_bound (B : ℕ) (hb : 0 < B) (xs : List ℕ) :
    B * word B xs ≤ B^xs.length * xs.sum := by
  induction xs with
  | nil => simp [word]
  | cons x xs ih =>
    rw [word,List.length_cons,List.sum_cons,pow_succ]
    have he := Nat.mul_le_mul_right (B*x) (Nat.one_le_pow xs.length B hb)
    nlinarith only [he,Nat.mul_le_mul_left B ih]

theorem word_split (B : ℕ) (hb : 0 < B) (xs ys : List ℕ) (hl : xs.length = ys.length) :
    ∃ h l : ℕ, B * (word B xs * word B ys.reverse) =
      l + B^xs.length * (dot xs ys + B*h) ∧
      B*l + B^xs.length * dot xs ys ≤ B^xs.length * (xs.sum * ys.sum) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨0,0,by simp [word,dot]⟩
    | cons => simp at hl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hh := Nat.succ.inj hl
      obtain ⟨h,l,he,hb'⟩ := ih ys hh
      refine ⟨h + word B xs * y, B * x * word B ys.reverse + B*l,?_,?_⟩
      · rw [List.reverse_cons,word_append,List.length_reverse,←hh,List.length_cons,pow_succ]
        simp only [dot,word,mul_zero,add_zero]
        linear_combination (norm := ring) B*he
      · rw [dot,List.length_cons,pow_succ,List.sum_cons,List.sum_cons]
        have ha := word_bound B hb ys.reverse
        rw [List.length_reverse,←hh,List.sum_reverse] at ha
        have h₁ := Nat.mul_le_mul_left (B*x) ha
        have h₂ := Nat.mul_le_mul_left B hb'
        have h₃ : 0 ≤ B^xs.length * B * xs.sum * y := Nat.zero_le _
        nlinarith only [h₁,h₂,h₃]

theorem word_middle (B : ℕ) (hb : 0 < B) (xs ys : List ℕ) (hl : xs.length = ys.length)
    (ht : xs.sum * ys.sum < B) :
    (B * (word B xs * word B ys.reverse) / B^xs.length) % B = dot xs ys := by
  obtain ⟨h,l,he,hs⟩ := word_split B hb xs ys hl
  have hp : 0 < B^xs.length := by positivity
  have hg := hs.trans_lt (Nat.mul_lt_mul_of_pos_left ht hp)
  have h₁ : l < B^xs.length := by
    apply Nat.lt_of_mul_lt_mul_left (a:=B)
    rw [mul_comm B (B^xs.length)]
    exact (Nat.le_add_right _ _).trans_lt hg
  have h₂ : dot xs ys < B := Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt hg)
  rw [he,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt h₁,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₂]

def limb : ℕ := 144
def radix : ℕ := 2^limb
def lookup (n x y : ℕ) : ℕ := ((radix*(x*y)) >>> (limb*n)) % radix

theorem lookup_correct (n : ℕ) (xs ys : List ℕ) (hl : xs.length = n) (hr : ys.length = n)
    (hx : xs.sum ≤ 2^71) (hy : ys.sum ≤ 2^71) :
    lookup n (word radix xs) (word radix ys.reverse) = dot xs ys := by
  have H : xs.sum * ys.sum < radix :=
    (Nat.mul_le_mul hx hy).trans_lt (by decide +kernel)
  rw [lookup,Nat.shiftRight_eq_div_pow,pow_mul,←hl]
  exact word_middle _ (by decide +kernel) xs ys (hl.trans hr.symm) H

end Impact.Cone
