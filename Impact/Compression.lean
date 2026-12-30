import Impact.Mixture
/-!
Moment compression by a single nonzero rate of either sign. The two
supporting polynomial inequalities are x(x-z)²(x+2z) ≥ 0 and (1-rx)² ≥ 0.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


namespace Cell
variable (c : Cell) {x v : ℝ → ℝ}

theorem moments_zero (hx : Continuous x) (h : ∀ t, 0 ≤ x t) :
    c.mass x = 0 ↔ c.mass (fun t => x t ^ 2) = 0 := by
  constructor
  · intro he
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact c.closed).exists_bound_of_continuousOn hx.continuousOn
    have hh := c.mass_mono (hx.pow 2) (continuous_const.mul hx : Continuous (fun t => C*x t))
      fun t ht => by
        rw [pow_two]
        apply mul_le_mul_of_nonneg_right _ (h t)
        exact (le_abs_self _).trans (hC t (c.sub ht))
    rw [c.mass_mul, he, mul_zero] at hh
    exact le_antisymm hh (c.mass_nn fun _ _ => sq_nonneg _)
  · intro he
    have hl := c.mean_sq hx (X:=c.mass x / c.len) (mul_div_cancel₀ _ c.pos.ne').symm
    rw [he] at hl
    by_contra hn
    exact (mul_pos c.pos (sq_pos_of_ne_zero (div_ne_zero hn c.pos.ne'))).not_ge hl

theorem fourth_bound (hx : Continuous x) (h : ∀ t, 0 ≤ x t)
    (z : ℝ) (hz : 0 ≤ z) :
    3 * z^2 * c.mass (fun t => x t^2) - 2 * z^3 * c.mass x ≤ c.mass (fun t => x t^4) := by
  rw [← c.mass_mul,← c.mass_mul,
    ← c.mass_sub (continuous_const.mul (hx.pow 2)) (continuous_const.mul hx)]
  apply c.mass_mono (by fun_prop) (by fun_prop)
  intro t _
  have hn := mul_nonneg (mul_nonneg (h t) (sq_nonneg (x t-z)))
    (add_nonneg (h t) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz))
  linarith

/-- One-side reduction. The last equality supplies an exact time budget
which is compatible with compression of the opposite side. -/
theorem one_side (hx : Continuous x) (h : ∀ t, 0 ≤ x t) :
    ∃ (w : Side) (r : ℝ), c.len * w.q = c.mass x ∧
      c.len * w.p = c.mass (fun t => x t ^ 2) ∧ c.len * w.e ≤ c.mass (fun t => x t ^ 4) ∧
      c.len * w.d = c.mass (fun t => 2 * r * x t - r^2 * x t^2) := by
  let Q := c.mass x
  let V := c.mass (fun t => x t ^ 2)
  have hq : 0 ≤ Q := c.mass_nn fun t _ => h t
  have hv : 0 ≤ V := c.mass_nn fun _ _ => sq_nonneg _
  have hl := c.pos
  by_cases eq : Q = 0
  · have ev : V = 0 := (c.moments_zero hx h).1 eq
    refine ⟨⟨0,0,le_rfl,le_rfl⟩,0,?_,?_,?_,?_⟩
    · change c.len * (0 * 0) = Q
      simp [eq]
    · change c.len * (0 * 0 ^ 2) = V
      simp [ev]
    · simp only [Side.e,zero_mul,mul_zero]
      exact c.mass_nn fun _ _ => by positivity
    · simp [Cell.mass_const]
  have ev : V ≠ 0 := mt (c.moments_zero hx h).2 eq
  let w : Side := ⟨Q^2 / V / c.len,V / Q,
    div_nonneg (div_nonneg (sq_nonneg _) hv) hl.le,div_nonneg hv hq⟩
  refine ⟨w, Q / V, ?_,?_,?_,?_⟩
  · change c.len * (Q^2 / V / c.len * (V / Q)) = Q
    field_simp
  · change c.len * (Q^2 / V / c.len * (V / Q)^2) = V
    field_simp
  · refine le_trans ?_ (c.fourth_bound hx h w.z w.zn)
    change c.len * (Q^2 / V / c.len * (V / Q)^4) ≤ 3 * (V/Q)^2 * V - 2 * (V/Q)^3 * Q
    apply le_of_eq
    field_simp
    ring
  · rw [c.mass_sub (continuous_const.mul hx) (continuous_const.mul (hx.pow 2)),
      c.mass_mul, c.mass_mul]
    change c.len * (Q^2 / V / c.len) = 2 * (Q/V) * Q - (Q/V)^2 * V
    field_simp
    ring

theorem fit (hv : Continuous v) :
    ∃ w : Mix, c.mass v = c.len * w.x ∧ c.mass (fun t => root (v t)) = c.len * w.z ∧
      c.len * w.a ≤ c.mass (fun t => v t ^ 2) ∧ c.len * w.b = c.mass (fun t => |v t|) := by
  let x := fun t => Real.sqrt (v t)
  let y := fun t => Real.sqrt (-v t)
  have hx : Continuous x := hv.sqrt
  have hy : Continuous y := hv.neg.sqrt
  obtain ⟨u,r,uq,up,ue,ud⟩ := c.one_side hx (fun _ => Real.sqrt_nonneg _)
  obtain ⟨w,s,wq,wp,we,wd⟩ := c.one_side hy (fun _ => Real.sqrt_nonneg _)
  have hxy : ∀ t, x t * y t = 0 := by
    intro t
    unfold x y
    rcases le_total 0 (v t) with h|h
    · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h),mul_zero]
    · rw [Real.sqrt_eq_zero_of_nonpos h,zero_mul]
  have space : u.d + w.d ≤ 1 := by
    apply le_of_mul_le_mul_left _ c.pos
    rw [mul_add, ud, wd, ← c.mass_add (by fun_prop) (by fun_prop), ← c.mass_const]
    apply c.mass_mono (by fun_prop) continuous_const
    intro t _
    nlinarith [sq_nonneg (1 - r * x t - s * y t),
      congrArg (fun z => 2*r*s*z) (hxy t)]
  have hm : ∀ t, x t ^ 2 - y t ^ 2 = v t ∧ x t ^ 2 + y t ^ 2 = |v t| ∧
      x t ^ 4 + y t ^ 4 = v t ^ 2 := by
    intro t
    unfold x y
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,pow_mul]
    rcases le_total 0 (v t) with h|h
    · rw [Real.sq_sqrt h,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h),abs_of_nonneg h]
      simp
    · rw [Real.sq_sqrt (neg_nonneg.mpr h), Real.sqrt_eq_zero_of_nonpos h,abs_of_nonpos h]
      simp
  refine ⟨⟨u,w,space⟩,?_,?_,?_,?_⟩
  · change c.mass v = c.len * (u.p - w.p)
    rw [mul_sub,up,wp,← c.mass_sub (hx.pow 2) (hy.pow 2)]
    exact c.mass_congr fun t _ => (hm t).1.symm
  · change c.mass (fun t => x t - y t) = c.len * (u.q - w.q)
    rw [mul_sub,uq,wq,c.mass_sub hx hy]
  · change c.len * (u.e + w.e) ≤ _
    rw [mul_add]
    apply (add_le_add ue we).trans_eq
    rw [← c.mass_add (hx.pow 4) (hy.pow 4)]
    exact c.mass_congr fun t _ => (hm t).2.2
  · change c.len * (u.p + w.p) = _
    rw [mul_add,up,wp,← c.mass_add (hx.pow 2) (hy.pow 2)]
    exact c.mass_congr fun t _ => (hm t).2.1
end Cell

theorem Tiles.compress {ι : Type} [Fintype ι] (p : Grid ι) {h : ℝ} (hp : p.Mesh h)
    {v : ℝ → ℝ} (hv : Round v) : ∃ w, p.Balanced w ∧ p.D w ≤ expense v ∧
      |impact v - p.J w| ≤ F (2*h) * expense v := by
  choose w hw using fun i => (p.cell i).fit hv.1
  refine ⟨w, ?_, ?_, coarse p hp hv.1 _ _ (fun i => (hw i).1) (fun i => (hw i).2.1)⟩
  · unfold Balanced
    simp_rw [← fun i => (hw i).1]
    exact (p.sum_mass _ (unit.intg hv.1)).trans hv.2
  · rw [D_eq,expense,← p.sum_mass _ (unit.intg (hv.1.pow 2)),← p.sum_mass _ (unit.intg hv.1.abs)]
    exact add_le_add (Finset.sum_le_sum fun i _ => (hw i).2.2.1)
      (Finset.sum_le_sum fun i _ => (hw i).2.2.2.le)

end Impact
