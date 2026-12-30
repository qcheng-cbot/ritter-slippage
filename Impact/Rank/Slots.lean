import Impact.Basic

/-! Base 2^(k+1) storage of signed coefficients. Only kernel arithmetic
is needed to check many coefficient signs with a single mask. -/
namespace Impact.Rank.Slots
open Finset

def base (k : ℕ) := 2^(k+1)

def mask (k n : ℕ) := 2^k * ((base k ^ n - 1) / (base k - 1))

theorem mask_eq (k n : ℕ) :
    mask k n = ∑ i ∈ range n, 2^k * base k ^ i := by
  have hb : 1 < base k := by unfold base;rw [pow_succ];have := Nat.two_pow_pos k;omega
  have hg := geom_sum_mul_add (base k-1) n
  rw [Nat.sub_add_cancel hb.le] at hg
  unfold mask
  rw [←hg,Nat.add_sub_cancel,mul_comm _ (base k - 1),
    Nat.mul_div_cancel_left _ (by omega),mul_sum]

theorem read (k : ℕ) (a : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, a i < base k)
    (j : ℕ) (hj : j < n) :
    (∑ i ∈ range n, a i * base k ^ i).testBit ((k+1)*j+k) = (a j).testBit k := by
  induction n generalizing j a with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ',pow_zero,mul_one,add_comm]
    have hw : (∑ i ∈ range n, a (i+1) * base k ^ (i+1)) =
        base k * ∑ i ∈ range n, a (i+1)*base k ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [pow_succ];ring
    rw [hw]
    have h0 := h 0 (by omega)
    cases j with
    | zero =>
      rw [mul_zero,zero_add]
      have hh := Nat.testBit_mod_two_pow (a 0 + base k * ∑ i ∈ range n, a (i+1)*base k ^ i)
        (k+1) k
      change (Nat.testBit (_ % base k) _) = _ at hh
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0,decide_eq_true (by omega),
        Bool.true_and] at hh
      exact hh.symm
    | succ j =>
      rw [Nat.mul_succ,add_comm _ (k+1),add_assoc,←Nat.testBit_shiftRight,
        Nat.shiftRight_eq_div_pow]
      change Nat.testBit ((_ + base k * _) / base k) _ = _
      rw [Nat.add_mul_div_left _ _ (show 0 < base k from Nat.two_pow_pos (k+1)),Nat.div_eq_of_lt h0,zero_add]
      exact ih (fun i => a (i+1)) (fun i hi => h _ (by omega)) j (by omega)

theorem sign (k n : ℕ) (a : ℕ → ℤ) (w : ℤ)
    (hw : w = ∑ i ∈ range n, a i * (base k : ℤ) ^ i)
    (hb : ∀ i < n, (a i).natAbs < 2^k)
    (hm : ((w+mask k n).toNat &&& mask k n) = mask k n) :
    ∀ i < n, 0 ≤ a i := by
  let c : ℕ → ℕ := fun i => (a i + (↑(2^k : ℕ) : ℤ)).toNat
  have hc : ∀ i < n, c i < base k := by
    intro i hi
    have := hb i hi
    unfold c base
    rw [pow_succ]
    omega
  have he : (w+mask k n).toNat = ∑ i ∈ range n, c i * base k ^ i := by
    suffices hx : w+mask k n = ((∑ i ∈ range n, c i * base k ^ i : ℕ) : ℤ) by
      rw [hx,Int.toNat_natCast]
    rw [hw,mask_eq,Nat.cast_sum,Nat.cast_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := hb i (mem_range.mp hi)
    have hh : (c i : ℤ) = a i + ↑(2^k : ℕ) := by unfold c;omega
    rw [Nat.cast_mul,Nat.cast_mul,hh,Nat.cast_pow (base k),add_mul]
  have hl : 2^k < base k := by unfold base;rw [pow_succ];have := Nat.two_pow_pos k;omega
  intro i hi
  have hs := congrArg (fun b : ℕ => b.testBit ((k+1)*i+k)) hm
  dsimp at hs
  rw [Nat.testBit_and,he,read k c n hc i hi,mask_eq,read k (fun _ => 2^k) n
    (fun _ _ => hl) i hi,Nat.testBit_two_pow] at hs
  by_contra! hneg
  have hz : c i < 2^k := by unfold c;have := Nat.two_pow_pos k;omega
  simp [Nat.testBit_lt_two_pow hz] at hs

end Impact.Rank.Slots
