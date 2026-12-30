import Impact.Mesh.Radical
/-! Estimate a complete set of grid origins and then use just the
origins in a short prefix. -/
noncomputable section
open Finset
namespace Impact.Mesh
open Phase
variable {f : ℝ → ℝ → ℝ} {h : ℝ} {n : ℕ}

theorem Loss.split (hf : Loss f) (hn : Step n h) (k : ℕ) :
    sheet f h (k+1) ≤ 2*sheet f (h/2) k + 2^k*(18*scale*(rad h)^2) := by
  let a (i : ℕ) := (i:ℝ)*(h/2/2^k)
  have hl (i) (hi : i ∈ range (2^k)) : 0 ≤ a i ∧ a i < h/2 :=
    origin (half_pos hn.pos) hi
  have hu : sheet f h (k+1) = ∑ i ∈ range (2^k), (f h (a i)+f h (a i+h/2)) := by
    unfold sheet
    rw [show (2:ℕ)^(k+1) = 2^k+2^k by rw [pow_succ];omega,sum_range_add,
      sum_add_distrib,pow_succ',← div_div]
    congr 1
    apply sum_congr rfl
    intro i _
    push_cast
    unfold a
    rw [add_mul,mul_div_cancel₀ _ (by positivity),add_comm]
  rw [hu]
  refine le_trans (sum_le_sum (s:=range (2^k))
    (fun i hi => hf.join hn (a i) (hl i hi).1 (hl i hi).2)) ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem Loss.average (hf : Loss f) (hn : Step n h) (k : ℕ) :
    sheet f h k ≤ 2^k*(allowance h+f (h/2^k) 0) := by
  induction k generalizing n h with
  | zero =>
    have ht : 0 ≤ allowance h := by unfold allowance scale;positivity
    simpa [sheet] using ht
  | succ k ih =>
    apply (hf.split hn k).trans
    rw [pow_succ' (2:ℝ) k,← div_div]
    have ha := mul_le_mul_of_nonneg_left (budget h) (show (0:ℝ) ≤ 2^k by positivity)
    have hb := mul_nonneg (show (0:ℝ) ≤ 2^k by positivity)
      (show 0 ≤ allowance h by unfold allowance scale;positivity)
    linarith only [ih hn.half,ha,hb]

theorem Loss.prefix_bound (hf : Loss f) (hn : Step n h) (k j : ℕ) :
    f h 0 ≤ 2^j * (allowance h + 2*scale*rad (h/2^(k+j))) + scale*(1/2^j)*rad h := by
  let e := scale*(1/2^j)*rad h
  let a (i : ℕ) := (i:ℝ)*(h/2^(k+j))
  have hi : 2^k ≤ (2:ℕ)^(k+j) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right k j)
  have hs : (∑ _ ∈ range (2^k), (f h 0-e)) ≤ ∑ i ∈ range (2^k), f h (a i) := by
    apply sum_le_sum
    intro i hi'
    have hc := origin hn.pos (show i ∈ range (2^(k+j)) from range_mono hi hi')
    have hm : a i/h ≤ 1/2^j := by
      rw [div_le_iff₀ hn.pos]
      have ht : (i:ℝ) ≤ 2^k := by exact_mod_cast (mem_range.mp hi').le
      unfold a
      refine (mul_le_mul_of_nonneg_right ht (div_nonneg hn.pos.le (by positivity))).trans ?_
      rw [pow_add]
      apply le_of_eq
      field_simp
    have he : scale*(a i/h)*rad h ≤ e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm scale_pos.le) (rad_nn _)
    linarith only [he,hf.shift hn (a i) hc.1 hc.2]
  have hv : (∑ i ∈ range (2^k), f h (a i)) ≤ sheet f h (k+j) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hi)
    intro i hi' _
    have hc := origin hn.pos hi'
    exact hf.nn hn (a i) hc.1 hc.2
  rw [sum_const,nsmul_eq_mul,card_range] at hs
  push_cast at hs
  have he := (hs.trans hv).trans (hf.average hn (k+j))
  have hh := mul_le_mul_of_nonneg_left (hf.crude (hn.subdivide (k+j)))
    (by positivity : (0:ℝ) ≤ 2^(k+j))
  rw [pow_add (2:ℝ) k j] at he hh
  change f h 0 ≤ _ + e
  rw [pow_add (2:ℝ) k j]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  linarith only [he,hh]

end Impact.Mesh
