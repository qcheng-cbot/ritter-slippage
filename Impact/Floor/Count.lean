import Impact.Floor.Improve
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix} {i j : Fin n}
open Ritter

theorem Small.amount (hn : Small n h) :
    tiny/2 ≤ ∑ i : Fin n, amp h i := by
  let m := ⌊tiny/h⌋₊
  have hm : (m:ℝ) ≤ tiny/h := Nat.floor_le (div_nonneg tiny_pos.le hn.pos.le)
  have hm1 : 1 ≤ m := Nat.le_floor (by
    rw [Nat.cast_one];exact (one_le_div hn.pos).2 hn.short)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm2 : m ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hn.pos).2
    (by linarith only [hn.eq,tiny_small]))
  have he : tiny/2 ≤ m*h := by
    have he : tiny/h < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀ hn.pos).1 he, mul_le_mul_of_nonneg_right h1 hn.pos.le]
  let f (k : ℕ) := if ((k:ℝ)+1)*h ≤ tiny then h else 0
  have ha : (∑ i : Fin n, amp h i) = ∑ k ∈ range n, f k := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n => amp h i),
       ←Fin.sum_univ_eq_sum_range f]
    refine sum_congr rfl fun j _ => ?_
    change amp h j.rev = _
    rw [amp,toEnd,show n-j.rev.val=j.val+1 by simp only [Fin.val_rev];omega,
      Nat.cast_add,Nat.cast_one]
  have hb : (∑ k ∈ range m, f k) = (m:ℝ)*h := by
    have ha (k) (hk : k ∈ range m) : f k = h := by
      have ht : (k:ℝ)+1 ≤ m := by exact_mod_cast (mem_range.mp hk)
      exact if_pos ((le_div_iff₀ hn.pos).1 (ht.trans hm))
    rw [sum_congr rfl ha,sum_const,card_range,nsmul_eq_mul]
  rw [ha]
  exact (he.trans_eq hb.symm).trans (sum_le_sum_of_subset_of_nonneg (range_mono hm2)
    (fun _ _ _ => by unfold f;split <;> simp [hn.pos.le]))

theorem Small.margin (hn : Small n h) :
    tiny/2*h^2 ≤ threshold - grid_threshold n hn.nat := by
  by_cases ha : threshold - grid_threshold n hn.nat ≤ h/1000
  · cases n with
    | zero => have hh := hn.nat;omega
    | succ n =>
      have hk : 0 < n := by
        by_contra! ht
        have he : n=0 := by omega
        have hf := hn.eq
        rw [he] at hf
        norm_num at hf
        linarith only [hf,hn.short,tiny_small]
      obtain ⟨a,b,v,hv⟩ := regular hn.toStep rfl hk ha (hn.short.trans tiny_small)
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hn.amount (sq_nonneg h)).trans (improve hn hv)
  have ht : tiny/2 ≤ 1/1000 := by linarith only [tiny_small]
  linarith only [lt_of_not_ge ha,mul_le_mul_of_nonneg_right ht (sq_nonneg h),
    mul_le_mul_of_nonneg_right hn.toStep.le hn.pos.le]

end Impact.Floor
