import Impact.Descent
import Impact.Quotient
/-!
At the boundary every nontrivial continuous round trip still has
strictly positive cost. The supremum in (44) is never a maximum.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Ritter

theorem strict_boundary {v : ℝ → ℝ} (h : trip v) (hn : nonzero v) :
    0 < triangle v + threshold * (A v+B v) := by
  let x := v ∘ fun t => max 0 (min 1 t)
  have hx : Continuous x := h.1.comp_continuous (by fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have he : EqOn x v (Icc 0 1) := by
    intro t ht
    dsimp only [x,Function.comp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  obtain ⟨t,ht,hv⟩ := hn
  have hh := Strict.strict_cost threshold_safe ⟨hx,(unit_eq he).trans h.2⟩
    ⟨t,ht,by rwa [he ht]⟩
  rw [impact_triangle hx he, expense_eq he] at hh
  exact hh

theorem strict_quotient {q : ℝ} (hq : q ∈ quotients) : q < 2*threshold := by
  obtain ⟨v,h,hn,rfl⟩ := hq
  obtain ⟨ha,hb⟩ := pos h hn
  let a := Real.sqrt (A v)
  let b := Real.sqrt (B v)
  have pa : 0 < a := Real.sqrt_pos.2 ha
  have pb : 0 < b := Real.sqrt_pos.2 hb
  have ea : a^2 = A v := Real.sq_sqrt ha.le
  have eb : b^2 = B v := Real.sq_sqrt hb.le
  have hk := div_pos pb pa
  have hn' : nonzero (dilate (b/a) v) := by
    obtain ⟨t,ht,hv⟩ := hn
    exact ⟨t,ht,mul_ne_zero (pow_ne_zero _ hk.ne') hv⟩
  have hh := strict_boundary (trip_mul h _) hn'
  rw [triangle_mul hk.le,A_mul,B_mul,← ea,← eb] at hh
  have he : (b/a)^3 * triangle v + threshold * ((b/a)^4*a^2+(b/a)^2*b^2) =
      (b/a)^3 * (triangle v + 2*threshold*(a*b)) := by field_simp;ring
  rw [he] at hh
  apply (div_lt_iff₀ (mul_pos pa pb)).2
  change -triangle v < 2*threshold*(a*b)
  linarith only [pos_of_mul_pos_right hh (pow_pos hk 3).le]

theorem nonattainment : sSup quotients ∉ quotients := by
  rw [xi,Series.exact_series.tsum_eq]
  exact fun h => (strict_quotient h).false

end Ritter
end Impact
