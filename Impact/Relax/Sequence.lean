import Impact.Relax.Truncate
import Impact.Quotient
/-! A maximizing sequence in a common bounded set, with volume bounded
away from zero. No equicontinuity of the trading rates is asserted. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax
open Strict
open Ritter

theorem calibrate {s : ℝ} (hs : 0 ≤ s) (ht : s < threshold) :
    ∃ v, Normalized v ∧ value v s < 0 := by
  have h : 2*s ∉ upperBounds quotients := by rw [← upper_criterion hs,exact_cut]; exact not_le.mpr ht
  change ¬ ∀ ⦃x⦄, x ∈ quotients → x ≤ 2*s at h
  push Not at h
  obtain ⟨q,⟨v,hv,hn,rfl⟩,h⟩ := h
  obtain ⟨ha,hb⟩ := pos hv hn
  let a := Real.sqrt (A v)
  let b := Real.sqrt (B v)
  have pa : 0 < a := Real.sqrt_pos.2 ha
  have pb : 0 < b := Real.sqrt_pos.2 hb
  have ea : a^2 = A v := Real.sq_sqrt ha.le
  have eb : b^2 = B v := Real.sq_sqrt hb.le
  let k := b/a
  have pk : 0 < k := div_pos pb pa
  let u := dilate k v
  have hu : trip u := trip_mul hv k
  let x := u ∘ fun t => max 0 (min 1 t)
  have hx : Continuous x := hu.1.comp_continuous (by fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have he : EqOn x u (Icc 0 1) := by
    intro t ht
    dsimp only [x,Function.comp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hA : energy x = A u := unit_eq fun _ ht => congrArg (· ^ 2) (he ht)
  have hB : size x = B u := unit_eq fun _ ht => congrArg abs (he ht)
  refine ⟨x,⟨⟨hx,(unit_eq he).trans hu.2⟩,?_⟩,?_⟩
  · rw [hA,hB,A_mul,B_mul,←ea,←eb]
    unfold k
    field_simp
  rw [value,impact_triangle hx he,expense_eq he]
  change triangle (dilate k v) + s*(A (dilate k v) + B (dilate k v)) < 0
  rw [triangle_mul pk.le,A_mul,B_mul,←ea,←eb]
  have hh : k^4 * a^2 + k^2 * b^2 = k^3 * (2*(a*b)) := by unfold k;field_simp;ring
  rw [hh]
  have hm : 2*s*(a*b) < -triangle v := (lt_div_iff₀ (mul_pos pa pb)).1 h
  linarith only [mul_lt_mul_of_pos_left hm (pow_pos pk 3)]

theorem capped {s : ℝ} (ht : s < threshold) :
    ∃ v, Limited v ∧ value v s < 0 := by
  have h1 : 1/50 < threshold := by linarith only [Witness.lower]
  let a := max (1/50) s
  have ha : 1/50 ≤ a := le_max_left _ _
  obtain ⟨u,hu,he⟩ := calibrate (show 0 ≤ a by linarith) (max_lt h1 ht)
  obtain ⟨v,hv,hh⟩ := truncate hu ha he
  exact ⟨v,hv,(add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show s ≤ a from le_max_right _ _) (expense_nn v))).trans_lt hh⟩

theorem minimizing :
    ∃ v : ℕ → ℝ → ℝ, (∀ n, Limited (v n)) ∧
      Tendsto (fun n => value (v n) threshold) atTop (𝓝 0) := by
  choose v hv hh using fun n => capped (sub_lt_self threshold (step_pos n))
  refine ⟨v,hv,?_⟩
  have ht : Tendsto (fun n => 2*step n) atTop (𝓝 0) := by simpa using step_lim.const_mul 2
  refine squeeze_zero (fun n => threshold_safe.2 _ (hv n).round) (fun n => ?_) ht
  have hn := hh n
  unfold value at hn ⊢
  linarith only [hn,mul_le_mul_of_nonneg_left (hv n).high (step_pos n).le]

end Impact.Relax
