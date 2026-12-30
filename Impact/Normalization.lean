import Impact.StockBound
/-!
Use the amplitude at which the two costs agree. A shape with a
substantial quotient must then have a substantial inventory.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict
variable {v : ℝ → ℝ}

structure Normalized (v : ℝ → ℝ) : Prop where
  round : Round v
  scale : energy v = size v

theorem Normalized.le_one (h : Normalized v) : size v ≤ 1 := by
  have hv := h.round.1
  have hm := unit.mass_mono (f:=fun x => 2*|v x|) (g:=fun x => v x ^ 2+1)
    (by fun_prop) (by fun_prop) (fun x _ => by nlinarith [sq_abs (v x),sq_nonneg (|v x|-1)])
  rw [unit.mass_mul,unit.mass_add (hv.pow 2) continuous_const,unit.mass_const,unit_len] at hm
  change 2*size v ≤ energy v+1*1 at hm
  linarith only [h.scale,hm]

theorem Normalized.neg (h : Normalized v) : Normalized (-v) := by
  refine ⟨neg_round h.round,?_⟩
  simp only [energy,size,Pi.neg_apply,neg_sq,abs_neg]
  exact h.scale

theorem small_size (hv : Continuous v) (hs : size v ≤ 1/2000) :
    -impact v ≤ size v/25 := by
  let z := fun t => root (v t)
  have hz : Continuous z := root_cont.comp hv
  rw [impact,form_eq _ _ hv hz]
  refine (neg_le_abs _).trans ((abs_mass unit).trans ?_)
  have he : size v / 25 = unit.mass (fun t => 1/25*|v t|) := by
    rw [unit.mass_mul,size]
    ring
  rw [he]
  apply setIntegral_mono_on (past_integrable hv hz).abs ((unit.intg hv.abs).const_mul _) unit.meas
  intro t ht
  have hp : |past z t| ≤ 1/25 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    exact (past_sq hv ht).trans (by linarith only [hs])
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

theorem small_stock (h : Normalized v) (hs : ∀ t ∈ unit.closed, |stock v t| ≤ floorS) :
    -impact v ≤ size v/25 := by
  have hv := h.round.1
  by_cases hb : size v ≤ 1/2000
  · exact small_size hv hb
  let z := fun t => root (v t)
  have hz : Continuous z := root_cont.comp hv
  let C := 25*(1/3125000+energy v/2500)
  have hi : -impact v ≤ unit.mass (fun t => (1/100)*|v t|+C) := by
    rw [impact,form_swap _ _ hv hz,Cell.mass,← integral_neg]
    apply setIntegral_mono_on (future_integrable hv hz).neg
      (((unit.intg hv.abs).const_mul _).add (unit.intg continuous_const)) unit.meas
    intro t ht
    change -(z t * future v t) ≤ (1/100)*|v t| + C
    have hh : (z t)^2 = |v t| := root_sq _
    unfold C
    linarith only [hh, stock_control h.round hs ht, sq_nonneg (z t+50*future v t)]
  rw [unit.mass_add (continuous_const.mul hv.abs) continuous_const,unit.mass_mul,
    unit.mass_const,unit_len] at hi
  change -impact v ≤ 1/100*size v + 1*C at hi
  unfold C at hi
  linarith only [hi,h.scale,lt_of_not_ge hb]

theorem Normalized.big (h : Normalized v) (hs : size v/25 < -impact v) :
    ∃ t ∈ unit.closed, floorS < |stock v t| := by
  by_contra! hn
  exact hs.not_ge (small_stock h hn)

end Strict
end Impact
