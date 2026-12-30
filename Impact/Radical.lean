import Impact.Arithmetic
/-!
Certified extraction of roots from rational approximations.
-/
namespace Impact.Numeric
noncomputable section

theorem iso_range (q : ℚ) (m : ℕ) (hm : 0 < m) :
    let r := (iso q m:ℝ)
    0 ≤ r ∧ r^2 ≤ max (q:ℝ) 0 ∧ (q:ℝ) ≤ (r+1/m)^2 := by
  let y : ℚ := (m:ℚ)^2 * max q 0
  let z := Nat.sqrt ⌊y⌋₊
  have hy : 0 ≤ y := by unfold y; positivity
  have hl : (z:ℚ)^2 ≤ y := by
    have hh : z^2 ≤ ⌊y⌋₊ := by rw [sq];exact Nat.sqrt_le _
    exact (show (z:ℚ)^2 ≤ ↑⌊y⌋₊ by exact_mod_cast hh).trans (Nat.floor_le hy)
  have hu : y ≤ ((z:ℚ)+1)^2 := by
    have hh : ⌊y⌋₊ + 1 ≤ (z+1)^2 := Nat.lt_succ_sqrt' _
    exact (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast hh)
  unfold y at hl hu
  have lo : (z:ℝ)^2 ≤ (m:ℝ)^2 * max (q:ℝ) 0 := by exact_mod_cast hl
  have up : (m:ℝ)^2 * max (q:ℝ) 0 ≤ ((z:ℝ)+1)^2 := by exact_mod_cast hu
  have he : (iso q m:ℝ) = (z:ℝ)/m := by
    change (((z:ℚ)/m:ℚ):ℝ) = _
    push_cast
    rfl
  dsimp only
  rw [he]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow]
    exact (div_le_iff₀ (by positivity)).2 (by linarith only [lo])
  · rw [← add_div,div_pow]
    exact (le_max_left (q:ℝ) 0).trans
      ((le_div_iff₀ (by positivity)).2 (by linarith only [up]))

theorem iso_good {q x : ℝ} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hl : r^2 ≤ max q 0) (hu : q ≤ (r+t)^2) (hq : |q-x| ≤ t^2) :
    |r-Real.sqrt x| ≤ 2*t := by
  obtain ⟨h1,h2⟩ := abs_le.mp hq
  have hn := Real.sqrt_nonneg x
  apply abs_le.mpr
  constructor
  · rw [le_sub_comm]
    exact (Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith [mul_nonneg hr ht]⟩
  · rw [sub_le_iff_le_add]
    have hh : x ≤ (Real.sqrt x)^2 := (Real.sqrt_le_iff.mp (le_refl (Real.sqrt x))).2
    apply le_of_sq_le_sq _ (by positivity)
    exact hl.trans (max_le (by nlinarith [mul_nonneg ht hn]) (sq_nonneg _))

theorem Good.rad {f : Eval} {x : ℝ} (h : Good f x) : Good (rad f) (Real.sqrt x) := by
  intro p hp
  let m := 2*p
  have hm : 0 < m := by unfold m; omega
  have hq := h (m^2) (pow_pos hm 2)
  rw [Nat.cast_pow,← one_pow 2 (M:=ℝ),← div_pow] at hq
  obtain ⟨hr,hl,hu⟩ := iso_range (f (m^2)) m hm
  refine (iso_good hr (by positivity) hl hu hq).trans_eq ?_
  unfold m
  push_cast
  field_simp

end
end Impact.Numeric
