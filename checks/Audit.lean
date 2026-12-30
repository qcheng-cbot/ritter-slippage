import Impact
/-! Literal statement for the normalized model, with no shorthand for the
    admissibility conditions, the kernel, or the signed square root. -/
open Set MeasureTheory Impact

example (s : ℝ) :
    (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) →
      (∫ t in (0:ℝ)..1, v t) = 0 →
      0 ≤ (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
        (t - u) ^ (-(1:ℝ) / 4) *
        (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|)) ↔
    (∑' k : ℕ, (Series.term k : ℝ)) ≤ s := by
  simpa only [Ritter.trip, Ritter.cost, Ritter.A, Ritter.B, Ritter.critical,
    triangle, and_imp] using Ritter.exact s

example (s : ℝ) :
    (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) →
      (∫ t in (0:ℝ)..1, v t) = 0 →
      0 ≤ (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
        (t - u) ^ (-(1:ℝ) / 4) *
        (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|)) ↔
    ∀ k : ℕ, (Fast.estimate k:ℝ) ≤ s := by
  simpa only [Ritter.trip, Ritter.cost, Ritter.A, Ritter.B,
    triangle, and_imp] using Ritter.safety_codes s

example (k : ℕ) :
    let q := ((∑ i ∈ Finset.range (k+1), Series.term i : ℚ) : ℝ)
    q ≤ Ritter.critical ∧ Ritter.critical ≤ q + 4/(8:ℝ)^k := by
  dsimp only
  rw [Rat.cast_sum, Series.finite_sum, Ritter.critical_eq]
  have ⟨hl,hu⟩ := Series.tail k
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at hu
  constructor <;> linarith

example :
    let v := Witness.finePath
    ContinuousOn v (Icc 0 1) ∧ (∫ t in (0:ℝ)..1, v t) = 0 ∧
    (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t, (t - u) ^ (-(1:ℝ) / 4) *
      (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
      (24594412/1000000000) * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|) < 0 :=
  ⟨Ritter.fine_path.1.1, Ritter.fine_path.1.2, Ritter.fine_path.2⟩

example (s : ℝ) :
    (∃ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Ioc (0:ℝ) 1)) ∧
      (∫ t in (0:ℝ)..1, v t) = 0 ∧
      (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
        (t - u) ^ (-(1:ℝ)/4) *
        (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        s * ((∫ t in (0:ℝ)..1, v t^2) + ∫ t in (0:ℝ)..1, |v t|) < 0) ↔
    s < ∑' k : ℕ, (Series.term k : ℝ) := by
  simpa only [FiniteRate.trips,and_assoc] using Ritter.finite_profit s

example (v : ℝ → ℝ) (hv : MemLp v 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hb : (∫ t in (0:ℝ)..1, v t) = 0)
    (hn : ¬ (∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), v t = 0)) :
    0 < (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
        (t - u) ^ (-(1:ℝ)/4) *
        (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        (∑' k : ℕ, (Series.term k : ℝ)) *
          ((∫ t in (0:ℝ)..1, v t^2) + ∫ t in (0:ℝ)..1, |v t|) :=
  Ritter.finite_strict (v:=v) ⟨hv,hb⟩ hn

example {M : ℝ} {m : ℝ → Mix} (hm : Relax.Schedule M m)
    (hz : Relax.I m + Ritter.critical * (Relax.A m + Relax.B m) = 0)
    (c r : ℝ) (hr : 0 < r) (hc : c ∈ Ioo (0:ℝ) 1)
    (hp : 0 < ∫ u in (0:ℝ)..c, Relax.X m u)
    (hmx : ∀ t ∈ Icc (0:ℝ) 1, (∫ u in (0:ℝ)..t, Relax.X m u) ≤
      ∫ u in (0:ℝ)..c, Relax.X m u) :
    0 < (volume.restrict (Ioc (0:ℝ) 1)) {t |
      t ∈ Ioo (c-r) (c+r) ∧ 0 < (m t).buy.p ∧ 0 < (m t).sell.p} := by
  rw [Ritter.critical_eq] at hz
  exact Choice.mixing hm hz ⟨hc,Or.inl ⟨hp,fun {t} ht => hmx t ht⟩⟩ hr

#print axioms Ritter.finite_exact
#print axioms Ritter.finite_profit
#print axioms Ritter.finite_strict
#print axioms Ritter.finite_zero
#print axioms Ritter.finite_unequal
#print axioms Ritter.finite_sup
#print axioms FiniteRate.absolute
#print axioms FiniteRate.triangle_eq
#print axioms FiniteRate.sharp
#print axioms FiniteRate.unequal
#print axioms FiniteRate.Scaled.positive
#print axioms Choice.necessary
#print axioms Choice.ordinary_strict
#print axioms Choice.mixing
#print axioms Choice.support
#print axioms Choice.one_way
#print axioms Choice.stock_future
#print axioms Moving.Held.transfer
#print axioms Moving.Held.gain
#print axioms Moving.Flag.flat
#print axioms Moving.Law.flat
#print axioms Moving.Flag.matched
#check Choice.necessary
#check Ritter.finite_exact
#check Ritter.finite_zero
#check Ritter.finite_sup
#check FiniteRate.unequal
#print axioms Fast.estimate
#print axioms Fast.Taylor.error
#print axioms Fast.matrix_approx
#print axioms Fast.DP.cover
#print axioms Fast.Channel.Spec.stable
#print axioms Fast.survives
#print axioms Fast.estimate_bounds
#print axioms Fast.limit
#print axioms Fast.quasi_polynomial
#print axioms Ritter.bounded_search
#print axioms Ritter.safety_codes
#check Ritter.bounded_search
#check Ritter.safety_codes
#check Fast.work_bound
#print axioms Numeric.Scan.maximum
#print axioms Numeric.algorithm_eq
#print axioms Tiles.finite_descent
#print axioms Ritter.fine_margin
#print axioms Ritter.short_margin
#check Ritter.fine_margin
#check Ritter.short_margin
#print axioms Ritter.fine_path
#print axioms Ritter.short_path
#check Ritter.fine_path
#check Ritter.short_path
#print axioms Ritter.speed_limit
#print axioms Ritter.flat_gap
#print axioms Ritter.oscillation
#print axioms Ritter.bracket
#print axioms Ritter.precision
#print axioms Ritter.strict_tests
#print axioms Illustration.lower
#print axioms Ritter.exact
#print axioms Ritter.enclosure
#print axioms Ritter.table_enclosure
#check Ritter.table_enclosure
#print axioms Ritter.profitable
#print axioms Ritter.unequal
#print axioms Ritter.xi
#print axioms Ritter.improve
#print axioms Ritter.strict_at_cut
#print axioms Ritter.nonattainment
#print axioms Series.exact_series
#print axioms Series.tail
#print axioms Series.term
#print axioms Numeric.algorithm_good
#print axioms Witness.lower
#check Ritter.exact
#check Ritter.xi
#check Ritter.unequal
#check Ritter.enclosure
#check Series.tail
#check Ritter.improve
#check Ritter.nonattainment
#eval Ritter.bracket 100
#eval Numeric.iso 2 100000
#eval Numeric.algorithm 1 2 10

#print axioms Relax.capped
#print axioms Relax.maximum
#print axioms Relax.attained
#print axioms Relax.Schedule.scale_safe
#check Relax.maximum
#check Relax.attained
#check Relax.capped

#print axioms Clock.conservation
#print axioms Clock.terminal
#print axioms Clock.torque_deriv
#print axioms Clock.Anchor.rate
#print axioms Ritter.terminal_profile
#print axioms Ritter.cusp_interval
#check Clock.conservation
#check Clock.terminal
#check Ritter.terminal_profile
#check Ritter.cusp_interval

/-! Open intervals and orientation at both kinds of nonzero extremum. -/
example {M : ℝ} {m : ℝ → Mix} (hm : Relax.Schedule M m) (hb : 0 < Relax.B m)
    (hz : Relax.I m + Ritter.critical * (Relax.A m+Relax.B m) = 0) {c : ℝ}
    (hc : c ∈ Ioo (0:ℝ) 1) (hp : 0 < ∫ u in (0:ℝ)..c, Relax.X m u)
    (hmax : ∀ t ∈ Icc (0:ℝ) 1, (∫ u in (0:ℝ)..t, Relax.X m u) ≤
      ∫ u in (0:ℝ)..c, Relax.X m u) :
    ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ Ioo (c-r) (c+r) ⊆ Ioc (0:ℝ) 1 ∧
      ∀ᵐ t : ℝ, t ∈ Ioo (c-r) (c+r) → (m t).buy.d+(m t).sell.d = 1 ∧
        e < (m t).buy.d ∧ e < (m t).sell.d ∧ 0 < (m t).buy.z ∧ 0 < (m t).sell.z ∧
        (1/2+Real.sqrt 3/4 < (m t).buy.d) ∧
        (7+4*Real.sqrt 3)*(m t).buy.z^2 < (m t).sell.z^2 := by
  have H : Choice.Peak (Relax.X m) c := ⟨hp,fun {t} ht => hmax t ht⟩
  obtain ⟨r,e,hr,he,hi,h⟩ := (Ritter.turning_profile hm hb hz).2 c ⟨hc,Or.inl H⟩
  refine ⟨r,e,hr,he,hi,?_⟩
  filter_upwards [h] with t ht hw
  obtain ⟨i,j,k,l,s,v,_⟩ := ht hw
  exact ⟨i,j,k,l,s,v H⟩

example {M : ℝ} {m : ℝ → Mix} (hm : Relax.Schedule M m) (hb : 0 < Relax.B m)
    (hz : Relax.I m + Ritter.critical * (Relax.A m+Relax.B m) = 0) {c : ℝ}
    (hc : c ∈ Ioo (0:ℝ) 1) (hp : (∫ u in (0:ℝ)..c, Relax.X m u) < 0)
    (hmin : ∀ t ∈ Icc (0:ℝ) 1, (∫ u in (0:ℝ)..c, Relax.X m u) ≤
      ∫ u in (0:ℝ)..t, Relax.X m u) :
    ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ Ioo (c-r) (c+r) ⊆ Ioc (0:ℝ) 1 ∧
      ∀ᵐ t : ℝ, t ∈ Ioo (c-r) (c+r) → (m t).buy.d+(m t).sell.d = 1 ∧
        e < (m t).buy.d ∧ e < (m t).sell.d ∧ 0 < (m t).buy.z ∧ 0 < (m t).sell.z ∧
        (1/2+Real.sqrt 3/4 < (m t).sell.d) ∧
        (7+4*Real.sqrt 3)*(m t).sell.z^2 < (m t).buy.z^2 := by
  have H : Choice.Peak (-(Relax.X m)) c := by
    refine ⟨by rw [Choice.stock_neg];exact neg_pos.mpr hp,?_⟩
    intro t ht
    change Strict.stock (-(Relax.X m)) t ≤ Strict.stock (-(Relax.X m)) c
    rw [Choice.stock_neg,Choice.stock_neg];exact neg_le_neg (hmin _ ht)
  obtain ⟨r,e,hr,he,hi,h⟩ := (Ritter.turning_profile hm hb hz).2 c ⟨hc,Or.inr H⟩
  refine ⟨r,e,hr,he,hi,?_⟩
  filter_upwards [h] with t ht hw
  obtain ⟨i,j,k,l,s,_,v⟩ := ht hw
  exact ⟨i,j,k,l,s,v H⟩

example {M : ℝ} {m : ℝ → Mix} (hm : Relax.Schedule M m)
    (hz : Relax.I m + Ritter.critical * (Relax.A m+Relax.B m) = 0) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Ioo 0 1) ∧ (∀ᵐ t ∂Relax.μ, x t = (m t).x) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (fun c => ∫ u in (0:ℝ)..c, (m u).x) (x t) t := by
  obtain ⟨hx,he,ht⟩ := Ritter.continuous_means hm hz (Relax.X m) (by simp)
  exact ⟨_,hx,he.symm,ht⟩

#print axioms Phase.bend_bound
#print axioms Phase.bend_future_bound
#print axioms Phase.Patch.control
#print axioms Phase.Control.double
#print axioms Phase.Control.gain
#print axioms Phase.twice
#print axioms Phase.Patch.represent
#print axioms Phase.smooth
#print axioms Phase.Tie.relation
#print axioms Phase.Tie.price
#print axioms Phase.majority_lower
#print axioms Phase.centered
#print axioms Phase.algebra
#print axioms Phase.dominance
#print axioms Ritter.turning_profile
#print axioms Ritter.continuous_means
#check Phase.algebra
#check Ritter.turning_profile
#check Ritter.continuous_means


/-! Stronger global tests at both kinds of nonzero extremum. -/
example {M : ℝ} {m : ℝ → Mix} (hm : Relax.Schedule M m) (hb : 0 < Relax.B m)
    (hz : Relax.I m + Ritter.critical * (Relax.A m+Relax.B m) = 0) {c : ℝ}
    (hc : c ∈ Ioo (0:ℝ) 1) (hp : 0 < ∫ u in (0:ℝ)..c, Relax.X m u)
    (hmax : ∀ t ∈ Icc (0:ℝ) 1, (∫ u in (0:ℝ)..t, Relax.X m u) ≤
      ∫ u in (0:ℝ)..c, Relax.X m u) :
    ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ Ioo (c-r) (c+r) ⊆ Ioc (0:ℝ) 1 ∧
      ∀ᵐ t : ℝ, t ∈ Ioo (c-r) (c+r) → (m t).buy.d+(m t).sell.d = 1 ∧
        e < (m t).buy.d ∧ e < (m t).sell.d ∧ 0 < (m t).buy.z ∧ 0 < (m t).sell.z ∧
        (16/17 < (m t).buy.d) ∧
        16*(m t).buy.z^2 < (m t).sell.z^2 := by
  have H : Choice.Peak (Relax.X m) c := ⟨hp,fun {t} ht => hmax t ht⟩
  obtain ⟨r,e,hr,he,hi,h⟩ := (Ritter.turning_stronger hm hb hz).2 c ⟨hc,Or.inl H⟩
  refine ⟨r,e,hr,he,hi,?_⟩
  filter_upwards [h] with t ht hw
  obtain ⟨i,j,k,l,s,v,_⟩ := ht hw
  exact ⟨i,j,k,l,s,v H⟩

example {M : ℝ} {m : ℝ → Mix} (hm : Relax.Schedule M m) (hb : 0 < Relax.B m)
    (hz : Relax.I m + Ritter.critical * (Relax.A m+Relax.B m) = 0) {c : ℝ}
    (hc : c ∈ Ioo (0:ℝ) 1) (hp : (∫ u in (0:ℝ)..c, Relax.X m u) < 0)
    (hmin : ∀ t ∈ Icc (0:ℝ) 1, (∫ u in (0:ℝ)..c, Relax.X m u) ≤
      ∫ u in (0:ℝ)..t, Relax.X m u) :
    ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ Ioo (c-r) (c+r) ⊆ Ioc (0:ℝ) 1 ∧
      ∀ᵐ t : ℝ, t ∈ Ioo (c-r) (c+r) → (m t).buy.d+(m t).sell.d = 1 ∧
        e < (m t).buy.d ∧ e < (m t).sell.d ∧ 0 < (m t).buy.z ∧ 0 < (m t).sell.z ∧
        (16/17 < (m t).sell.d) ∧
        16*(m t).sell.z^2 < (m t).buy.z^2 := by
  have H : Choice.Peak (-(Relax.X m)) c := by
    refine ⟨by rw [Choice.stock_neg];exact neg_pos.mpr hp,?_⟩
    intro t ht
    change Strict.stock (-(Relax.X m)) t ≤ Strict.stock (-(Relax.X m)) c
    rw [Choice.stock_neg,Choice.stock_neg];exact neg_le_neg (hmin _ ht)
  obtain ⟨r,e,hr,he,hi,h⟩ := (Ritter.turning_stronger hm hb hz).2 c ⟨hc,Or.inr H⟩
  refine ⟨r,e,hr,he,hi,?_⟩
  filter_upwards [h] with t ht hw
  obtain ⟨i,j,k,l,s,_,v⟩ := ht hw
  exact ⟨i,j,k,l,s,v H⟩

example {s : ℝ} (hs : 49/2000 ≤ s) {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioc (0:ℝ) 1)))
    (hb : (∫ t in (0:ℝ)..1, v t) = 0)
    (hn : (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t, (t-u)^(-(1:ℝ)/4) *
      (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
      s * ((∫ t in (0:ℝ)..1, v t^2) + ∫ t in (0:ℝ)..1, |v t|) < 0) :
    let b := (∫ t in (0:ℝ)..1, |v t|)
    b / Real.sqrt 3 < Real.sqrt (∫ t in (0:ℝ)..1, (|v t|-b)^2) :=
  Ritter.variation_required ⟨hv,hb⟩ (by linarith only [hs]) hn

#print axioms Whole.poly_nn
#print axioms Whole.potential
#print axioms Whole.energy
#print axioms Whole.step_test
#print axioms Whole.contract
#print axioms Whole.contract_l2
#print axioms Whole.dissipation_l2
#print axioms Whole.projected_l2
#print axioms Whole.test_nn
#print axioms Whole.cap
#print axioms Whole.optimal_volume
#print axioms Whole.every_pair
#print axioms Whole.concentration
#print axioms Whole.variance_id
#print axioms Whole.deviation
#print axioms Ritter.concentration
#print axioms Ritter.variation_required
#print axioms Ritter.turning_stronger
#print axioms Ritter.global_pair
#check Ritter.global_pair
#check Ritter.turning_stronger
#check Ritter.variation_required


/- Literal fixed-block statement. Idle times are unrestricted. -/
example (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/20000 ∧
      ∀ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Ioc (0:ℝ) 1)) →
      (∫ t in (0:ℝ)..1, v t) = 0 →
      ∀ (S : Set ℝ) (b : ℝ → Fin M),
        (∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), t ∈ S) →
        MonotoneOn b S → (∀ t ∈ S, ∀ u ∈ S, b t = b u → 0 ≤ v t*v u) →
        ¬v =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] 0 →
        ∀ s, (∑' k : ℕ, (Series.term k : ℝ))-δ ≤ s →
        0 < (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
          (t - u) ^ (-(1:ℝ) / 4) *
          (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
          s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|) := by
  obtain ⟨δ,hδ,hd,h⟩ := Ritter.block_gap M
  exact ⟨δ,hδ,hd,fun v hv hb S b hs hm hu hn =>
    (h v ⟨hv,hb⟩ ⟨S,b,hs,hm,hu⟩ hn).2⟩

#print axioms Bins.floor_vol
#print axioms Bins.reduce
#print axioms Bins.Pair.cost
#print axioms Bins.settle
#print axioms Bins.lower
#print axioms Bins.detected_time
#print axioms Bins.End.window
#print axioms Bins.End.ready
#print axioms Bins.End.bins
#print axioms Bins.uniform
#print axioms Bins.promote
#print axioms Bins.duration
#print axioms Bins.Together.bounds
#print axioms Bins.Site.patterns
#print axioms Bins.ratio
#print axioms Bins.fees
#print axioms Bins.imbalance
#print axioms Bins.Blocks.missing
#print axioms Ritter.near_bins
#print axioms Ritter.critical_bins
#print axioms Ritter.fee_imbalance
#print axioms Ritter.word_gap
#print axioms Ritter.block_gap
#check Ritter.critical_bins
#check Ritter.block_gap


#print axioms Rank.Slots.sign
#print axioms Rank.Radial.full_ok
#print axioms Rank.MatrixData.energy
#print axioms Rank.safe
#print axioms Rank.Guard.large
#print axioms Rank.Guard.small
#print axioms Rank.Bounds.lower
#print axioms Rank.Slope.average
#print axioms Rank.separate
#print axioms Rank.tail_pair
#print axioms Rank.shield
#print axioms Rank.bridge_ok
#print axioms Rank.trapezoid
#print axioms Rank.code_le
#print axioms Rank.Supports.mix
#print axioms Rank.Supports.total
#print axioms Rank.Fields.ledger
#print axioms Rank.MatrixData.spend_panel
#print axioms Sheets.C0.funded_all
#print axioms Gap.Panels.Run.build
#print axioms Sheets.C0.pos
#print axioms Sheets.impossible
#print axioms Sheets.C0.valid
#print axioms Sheets.C0.windows
#print axioms Sheets.tables
#print axioms Sheets.upper
#print axioms Sheets.strict
#print axioms Ritter.reserve

#print axioms Rate.ordered_form
#print axioms Rate.sector
#print axioms Rate.reciprocal
#print axioms Rate.bump_full
#print axioms Rate.square_estimate
#print axioms Rate.dyad_bound
#print axioms Rate.exit_band
#print axioms Rate.two_cuts
#print axioms Rate.edge_cost
#print axioms Rate.test
#print axioms Rate.short_lower
#print axioms Rate.long_band
#print axioms Rate.choose_cell
#print axioms Rate.cluster_floor
#print axioms Rate.scaled_gap
#print axioms Rate.GapBound.quotient
#print axioms Rate.mesh_gap
#print axioms Rate.sharp_order
#print axioms Rate.polish_blocks
#print axioms Rate.same
#print axioms Rate.missing_blocks
#print axioms Rate.fee_product
#print axioms Ritter.block_fee_exact
#print axioms Ritter.finite_block_fee
#print axioms Ritter.block_profit
#print axioms Ritter.block_product
#print axioms Ritter.block_basic
#print axioms Ritter.block_mesh
#print axioms Ritter.block_rate
#print axioms Ritter.forced_words
#check Ritter.block_rate
#check Ritter.forced_words

#print axioms Fine.flow_valid
#print axioms Fine.valid
#print axioms Fine.witness
#print axioms Fine.sharp
#print axioms Fine.continuous_witness
#print axioms Ritter.refined_enclosure
#print axioms Ritter.refined_margin
#check Ritter.refined_enclosure
#check Ritter.refined_margin

#check Impact.Rank.Plan.complete
#check Impact.Ritter.one_fortieth
#check Impact.Ritter.reserve40
#print axioms Impact.Ritter.reserve40
#print axioms Impact.Rank.Plan.complete
#print axioms Impact.Sheets.checked
#print axioms Impact.Ritter.one_fortieth

#print axioms Impact.Cone.tilted
#print axioms Impact.Cone.charge_eq
#print axioms Impact.Cone.charges
#print axioms Impact.Cone.word_split
#print axioms Impact.Cone.lookup_correct
#print axioms Impact.Cone.Row.middle
#print axioms Impact.Rank.inner
#print axioms Impact.Rank.close_pair
#print axioms Impact.Rank.MatrixData.psd
#print axioms Impact.Rank.floor_discount
#print axioms Impact.Rank.link_discount
#print axioms Impact.Rank.MatrixData.row_price
#print axioms Impact.Rank.MatrixData.row_bound
#print axioms Impact.Rank.MatrixData.graph
#print axioms Impact.Rank.deficit
#print axioms Impact.Cone.missed_of_paid
#print axioms Impact.Cone.Tile.bound
#print axioms Impact.Cone.sound
#print axioms Impact.Cone.complete
#print axioms Impact.Cone.joined
#print axioms Impact.Cone.joined_sum
#print axioms Impact.Sheets.charges
#print axioms Impact.Sheets.C0.outside
#print axioms Impact.Sheets.C0.restricted
#print axioms Impact.Sheets.C0.applies
#print axioms Impact.Sheets.C0.locate
#print axioms Impact.Sheets.C0.certificate
#print axioms Impact.Sheets.Ca.pos
#print axioms Impact.Sheets.Ca.applies
#print axioms Impact.Sheets.Ca.locate
#print axioms Impact.Sheets.Ca.certificate
#print axioms Impact.Sheets.Ca.windows
#print axioms Impact.Sheets.Cb.pos
#print axioms Impact.Sheets.Cb.applies
#print axioms Impact.Sheets.Cb.locate
#print axioms Impact.Sheets.Cb.certificate
#print axioms Impact.Sheets.Cb.windows
#print axioms Impact.Sheets.Cc.pos
#print axioms Impact.Sheets.Cc.applies
#print axioms Impact.Sheets.Cc.locate
#print axioms Impact.Sheets.Cc.certificate
#print axioms Impact.Sheets.Cc.windows
#print axioms Impact.Sheets.Cd.pos
#print axioms Impact.Sheets.Cd.applies
#print axioms Impact.Sheets.Cd.locate
#print axioms Impact.Sheets.Cd.certificate
#print axioms Impact.Sheets.Cd.windows
#print axioms Impact.Sheets.Ce.pos
#print axioms Impact.Sheets.Ce.applies
#print axioms Impact.Sheets.Ce.locate
#print axioms Impact.Sheets.Ce.certificate
#print axioms Impact.Sheets.Ce.windows
#print axioms Impact.Sheets.Cf.pos
#print axioms Impact.Sheets.Cf.applies
#print axioms Impact.Sheets.Cf.locate
#print axioms Impact.Sheets.Cf.certificate
#print axioms Impact.Sheets.Cf.windows
#print axioms Impact.Sheets.Ch.pos
#print axioms Impact.Sheets.Ch.applies
#print axioms Impact.Sheets.Ch.locate
#print axioms Impact.Sheets.Ch.certificate
#print axioms Impact.Sheets.Ch.windows
#print axioms Impact.Sheets.Ci.pos
#print axioms Impact.Sheets.Ci.applies
#print axioms Impact.Sheets.Ci.locate
#print axioms Impact.Sheets.Ci.certificate
#print axioms Impact.Sheets.Ci.windows
#print axioms Impact.Sheets.Cj.pos
#print axioms Impact.Sheets.Cj.applies
#print axioms Impact.Sheets.Cj.locate
#print axioms Impact.Sheets.Cj.certificate
#print axioms Impact.Sheets.Cj.windows
#print axioms Impact.Sheets.Ck.pos
#print axioms Impact.Sheets.Ck.applies
#print axioms Impact.Sheets.Ck.locate
#print axioms Impact.Sheets.Ck.certificate
#print axioms Impact.Sheets.Ck.windows
#print axioms Impact.Sheets.Cl.pos
#print axioms Impact.Sheets.Cl.applies
#print axioms Impact.Sheets.Cl.locate
#print axioms Impact.Sheets.Cl.certificate
#print axioms Impact.Sheets.Cl.windows
#print axioms Impact.Sheets.Cm.pos
#print axioms Impact.Sheets.Cm.applies
#print axioms Impact.Sheets.Cm.locate
#print axioms Impact.Sheets.Cm.certificate
#print axioms Impact.Sheets.Cm.windows
#print axioms Impact.Sheets.Cn.pos
#print axioms Impact.Sheets.Cn.applies
#print axioms Impact.Sheets.Cn.locate
#print axioms Impact.Sheets.Cn.certificate
#print axioms Impact.Sheets.Cn.windows
#print axioms Impact.Sheets.Co.pos
#print axioms Impact.Sheets.Co.applies
#print axioms Impact.Sheets.Co.locate
#print axioms Impact.Sheets.Co.certificate
#print axioms Impact.Sheets.Co.windows
#print axioms Impact.Sheets.C0.assured_append
#print axioms Impact.Sheets.C0.caps_append
