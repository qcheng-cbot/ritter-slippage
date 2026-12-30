import Impact.Horizon.Examples
import Impact.Horizon.Classifier
open Set MeasureTheory Impact

/-! The original model in integral form, with all scale factors visible. -/
example {T a u η : ℝ} (hT : 0 < T) (ha : 0 < a) (hu : 0 < u) (hη : 0 < η) (σ : ℝ) :
    (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 T) → (∫ t in (0:ℝ)..T, v t) = 0 →
     0 ≤ a * Real.sqrt u *
        (∫ t in (0:ℝ)..T, v t * ∫ x in (0:ℝ)..t, (t-x)^(-(1:ℝ)/4) *
            (if 0 ≤ v x then Real.sqrt (v x) else -Real.sqrt (-v x))) +
        η * (∫ t in (0:ℝ)..T, v t ^ 2) + σ * (∫ t in (0:ℝ)..T, |v t|)) ↔
    a^2 * u * T^(3/2:ℝ) * (∑' k, (Series.term k:ℝ))^2 ≤ η * σ := by
  simpa only [Horizon.safe,Horizon.roundTrip,Horizon.total,Horizon.response,Horizon.past,
    Horizon.square,Horizon.gross,and_imp] using Horizon.physical hT ha hu hη σ

example {s x : ℝ} (hs : 0 < s) :
    (∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) ∧ (∫ t in (0:ℝ)..1, v t) = 0 ∧
      (∃ t ∈ Icc (0:ℝ) 1, v t ≠ 0) ∧
      x = ((∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t, (t-u)^(-(1:ℝ)/4) *
          (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        s * (∫ t in (0:ℝ)..1, v t ^ 2) + s * (∫ t in (0:ℝ)..1, |v t|)) /
        (∫ t in (0:ℝ)..1, |v t|)) ↔
    (s^2 - (∑' k : ℕ, (Series.term k:ℝ))^2) / s < x := by
  have h := Set.ext_iff.mp (Horizon.ray s hs) x
  simpa only [Horizon.values,Horizon.average,Horizon.roundTrip,Horizon.active,Horizon.total,
    Horizon.response,Horizon.past,Horizon.square,Horizon.gross,one_mul,Set.mem_setOf_eq,
    Set.mem_Ioi,Ritter.critical,and_assoc] using h

#print axioms Impact.Horizon.bounds
#print axioms Impact.Horizon.digits
#print axioms Impact.Horizon.no_search
#print axioms Impact.Horizon.tests
#print axioms Impact.Horizon.midpoint
#print axioms Impact.Horizon.relative
#print axioms Impact.Horizon.xi_enclosure
#print axioms Impact.Horizon.exact_series
#print axioms Impact.Horizon.answer
#print axioms Impact.Horizon.fee_range
#print axioms Impact.Horizon.high_low
#print axioms Impact.Horizon.coord_of_shape
#print axioms Impact.Horizon.describe
#print axioms Impact.Horizon.realize
#print axioms Impact.Horizon.average_of
#print axioms Impact.Horizon.close_to
#print axioms Impact.Horizon.strict_curve
#print axioms Impact.Horizon.approach_curve
#print axioms Impact.Horizon.sharp
#print axioms Impact.Horizon.complete_square
#print axioms Impact.Horizon.active_ratio
#print axioms Impact.Horizon.stability
#print axioms Impact.Horizon.strict_cost
#print axioms Impact.Horizon.unit_cut
#print axioms Impact.Horizon.ray
#print axioms Impact.Horizon.reserve_per_volume
#print axioms Impact.Horizon.scaled_witness
#print axioms Impact.Horizon.choose_shape
#print axioms Impact.Horizon.hit_price
#print axioms Impact.Horizon.all_prices
#print axioms Impact.Horizon.zero_of_inactive
#print axioms Impact.Horizon.price_pos
#print axioms Impact.Horizon.test
#print axioms Impact.Horizon.strictly_safe
#print axioms Impact.Horizon.common
#print axioms Impact.Horizon.profitable
#print axioms Impact.Horizon.tilt_pos
#print axioms Impact.Horizon.cutoff_pos
#print axioms Impact.Horizon.map_unit
#print axioms Impact.Horizon.map_time
#print axioms Impact.Horizon.shorten
#print axioms Impact.Horizon.lengthen
#print axioms Impact.Horizon.change
#print axioms Impact.Horizon.unit_change
#print axioms Impact.Horizon.trips
#print axioms Impact.Horizon.active_iff
#print axioms Impact.Horizon.square_eq
#print axioms Impact.Horizon.gross_eq
#print axioms Impact.Horizon.positive
#print axioms Impact.Horizon.past_eq
#print axioms Impact.Horizon.response_eq
#print axioms Impact.Horizon.total_eq
#print axioms Impact.Horizon.cutoff_sq
#print axioms Impact.Horizon.horizon_test
#print axioms Impact.Horizon.physical
#print axioms Impact.Horizon.last_exact
#print axioms Impact.Ritter.lag_edge
#print axioms Impact.Ritter.lag_reserve
#print axioms Impact.Ritter.exact
#print axioms Impact.Ritter.finite_strict
#print axioms Impact.Ritter.bounded_search
#print axioms Impact.Ritter.nonattainment
#print axioms Impact.Ritter.unequal
#print axioms Impact.Ritter.block_rate
#print axioms Impact.Horizon.criterion
#print axioms Impact.Horizon.protect
#print axioms Impact.Horizon.detect

