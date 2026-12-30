import Impact.Fine.Direct
import Impact.Rate.Consequence
import Impact.Sheets.Result
import Impact.Bins.Blocks
import Impact.Whole.Stronger
import Impact.Whole.Ordinary
import Impact.Phase.Results
import Impact.Clock.Results
import Impact.Relax.Maximum
import Impact.Finite.Results
import Impact.Nonattainment
import Impact.Speed
import Impact.Illustration
import Impact.Accuracy
import Impact.Fast.Count
import Impact.Explicit
import Impact.Gap.Result
import Impact.Floor.Series
import Impact.Weave.Detail
/-!
Public interface. The integrals here use [0,1] with a causal
quarter-power kernel and the signed square root. All theorems
refer to the same critical value.
-/
open Set MeasureTheory
namespace Impact.Ritter

noncomputable def critical : ℝ := ∑' k, (Series.term k : ℝ)
noncomputable def cost (v : ℝ → ℝ) (s : ℝ) := triangle v + s*(A v + B v)

theorem critical_eq : critical = threshold := Series.exact_series.tsum_eq

theorem enclosure :
    24594412 / 1000000000 < critical ∧ critical ≤ 2484 / 100000 := by
  rw [critical_eq]
  exact ⟨by linarith only [Witness.lower], Sheets.upper⟩

theorem table_enclosure :
    2459441216/100000000000 < critical ∧ critical ≤ 2484/100000 := by
  rw [critical_eq]
  refine ⟨?_, Sheets.upper⟩
  have h := Cert.verify_sound Witness.sc Witness.rates _ _ Witness.boxes Witness.stronger
  push_cast at h
  exact h

/-- The 1,024-cell schedule gives this strict lower bound. -/
theorem refined_enclosure :
    2459460426199/100000000000000 < critical ∧ critical ≤ 2484/100000 := by
  rw [critical_eq]
  exact ⟨Fine.sharp,Sheets.upper⟩

def bracket (m : ℕ) : ℚ × ℚ :=
  Accuracy.refine (2459460426199 / 100000000000000) (2484 / 100000) m

theorem precision (m : ℕ) (hm : 0 < m) : Accuracy.Bracket (bracket m) critical m := by
  rw [critical_eq]
  unfold bracket
  apply Accuracy.refine_good _ _ hm
  · push_cast
    exact Fine.sharp.le
  · push_cast
    exact Sheets.upper

theorem strict_tests (s : ℝ) :
    (s < critical ↔ ∃ m : ℕ, 0 < m ∧ s < ((bracket m).1:ℝ)) ∧
    (critical < s ↔ ∃ m : ℕ, 0 < m ∧ ((bracket m).2:ℝ) < s) :=
  Accuracy.both precision s

theorem exact (s : ℝ) :
    (∀ v, trip v → 0 ≤ cost v s) ↔ critical ≤ s := by
  by_cases hs : 0 ≤ s
  · rw [critical_eq,← exact_cut]
    simp only [RitterSafe,hs,true_and,trip,cost,A,B,and_imp]
  have hn := lt_of_not_ge hs
  rw [critical_eq]
  refine iff_of_false ?_ (not_le.mpr (hn.trans strict_pos))
  intro h
  have h0 : RitterSafe 0 := by
    refine ⟨le_rfl, fun v hv hz => ?_⟩
    have hh := h v ⟨hv,hz⟩
    by_cases he : nonzero v
    · obtain ⟨ha,hb⟩ := pos ⟨hv,hz⟩ he
      rw [zero_mul,add_zero]
      exact hh.trans
        (by unfold cost;linarith only [mul_neg_of_neg_of_pos hn (add_pos ha hb)])
    · rw [(zero_case he).1,zero_mul,add_zero]
  exact strict_pos.not_ge ((exact_cut 0).1 h0)

/-- A second evaluation algorithm. The number of candidate extensions,
counted before pruning, is bounded as a function of the precision index. -/
theorem bounded_search (k : ℕ) :
    (Fast.estimate k:ℝ) ≤ critical ∧
    critical ≤ (Fast.estimate k:ℝ) + 4/(8:ℝ)^k ∧
    Fast.work k (Net.size (Fast.N k)) ≤ 2^(8192*(k+1)^3) := by
  rw [critical_eq]
  obtain ⟨hl,hu⟩ := Fast.estimate_bounds k
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at hu
  exact ⟨hl,hu,Fast.quasi_polynomial k⟩

theorem safety_codes (s : ℝ) :
    (∀ v, trip v → 0 ≤ cost v s) ↔ ∀ k, (Fast.estimate k:ℝ) ≤ s := by
  rw [exact,critical_eq,← exact_cut,Fast.characterization]

theorem profitable (s : ℝ) :
    (∃ v, trip v ∧ cost v s < 0) ↔ s < critical := by
  rw [←not_le,←exact]
  push Not
  rfl

theorem explicit_cost {v : ℝ → ℝ} {s m : ℝ} (h : Round v ∧ impact v + s * expense v < m) :
    trip v ∧ cost v s < m := by
  have he : EqOn v v (Icc 0 1) := fun _ _ => rfl
  refine ⟨⟨h.1.1.continuousOn,(unit_eq he).symm.trans h.1.2⟩,?_⟩
  simpa only [impact_triangle h.1.1 he,expense_eq he,cost,A,B] using h.2

/-- A continuous, volume-neutral example specified at the rate level. -/
theorem refined_margin :
    trip Fine.path ∧ cost Fine.path (1229730213/50000000000) < -(6/10000000000000) :=
  explicit_cost Fine.continuous_witness

theorem fine_margin :
    trip Witness.finePath ∧ cost Witness.finePath (24594412/1000000000) < -(16/10000000000000) := by
  have h := explicit_cost Witness.fine
  exact ⟨h.1,h.2.trans_le (by norm_num)⟩

theorem short_margin :
    trip Witness.shortPath ∧ cost Witness.shortPath (24/1000) < -(24/10000000) := by
  have h := explicit_cost Witness.short
  exact ⟨h.1,h.2.trans_le (by norm_num)⟩

theorem fine_path : trip Witness.finePath ∧ cost Witness.finePath (24594412/1000000000) < 0 :=
  ⟨fine_margin.1,fine_margin.2.trans (by norm_num)⟩

theorem short_path : trip Witness.shortPath ∧ cost Witness.shortPath (24/1000) < 0 :=
  ⟨short_margin.1,short_margin.2.trans (by norm_num)⟩

theorem strict_at_cut {v : ℝ → ℝ} (hv : trip v) (hn : nonzero v) :
    0 < cost v critical := by
  rw [critical_eq]
  exact strict_boundary hv hn

theorem improve {v : ℝ → ℝ} (h : trip v) (hn : nonzero v)
    {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ u, trip u ∧ (∀ t ∈ Icc (0:ℝ) 1, |u t - v t| < ε) ∧ cost u s < cost v s := by
  let x := v ∘ fun t => max 0 (min 1 t)
  have hx : Continuous x := h.1.comp_continuous (by fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have he : EqOn x v (Icc 0 1) := by
    intro t ht
    dsimp only [x,Function.comp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  obtain ⟨t,ht,hv⟩ := hn
  obtain ⟨u,hu,hc,hb⟩ := Strict.descent ⟨hx,(unit_eq he).trans h.2⟩
    ⟨t,ht,by rwa [he ht]⟩ hs hε
  have eu : EqOn u u (Icc 0 1) := fun _ _ => rfl
  refine ⟨u,⟨hu.1.continuousOn,(unit_eq eu).symm.trans hu.2⟩,
    fun r hr => by rw [←he hr];exact hc _,?_⟩
  unfold Strict.value at hb
  rw [impact_triangle hu.1 eu,expense_eq eu,impact_triangle hx he,expense_eq he] at hb
  exact hb

theorem unequal {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    permitted η σ ↔ critical^2 ≤ η*σ := by
  rw [critical_eq,product_criterion hη hσ]

/-- With arbitrary finite-energy rates the threshold is the same. -/
theorem finite_exact (s : ℝ) :
    (∀ v, FiniteRate.trips v → 0 ≤ cost v s) ↔ critical ≤ s := by
  constructor
  · intro h
    exact (exact s).1 (fun v hv => h v ⟨FiniteRate.of_cont hv.1,hv.2⟩)
  rw [critical_eq]
  exact fun hs _ hv => FiniteRate.safe hs hv

/-- A numerical safety margin per unit of combined turnover and energy. -/
theorem reserve {v : ℝ → ℝ} (hv : FiniteRate.trips v) :
    661/225000*(A v+B v) ≤ cost v (1/36) := by
  have hh := (finite_exact _).2 table_enclosure.2 v hv
  unfold cost at *
  linarith only [hh]

theorem finite_profit (s : ℝ) :
    (∃ v, FiniteRate.trips v ∧ cost v s < 0) ↔ s < critical := by
  rw [←not_le,←finite_exact]
  push Not
  rfl

theorem finite_strict {v : ℝ → ℝ} (hv : FiniteRate.trips v) (hn : ¬v =ᵐ[Relax.μ] 0) :
    0 < cost v critical := by
  rw [critical_eq]
  exact FiniteRate.strict le_rfl hv.1 hv.2 hn

theorem finite_zero {v : ℝ → ℝ} (hv : FiniteRate.trips v) {s : ℝ} (hs : critical ≤ s) :
    cost v s = 0 ↔ v =ᵐ[Relax.μ] 0 := by
  rw [critical_eq] at hs
  constructor
  · exact fun hz => by_contra (fun hn => (FiniteRate.strict hs hv.1 hv.2 hn).ne' hz)
  intro hn
  obtain ⟨hi,ha,hb⟩ := FiniteRate.zero_case hv.1 hn
  rw [cost,hi,ha,hb];ring

/-- Uniform reserve at a common fee of one fortieth. -/
theorem reserve40 {v : ℝ → ℝ} (hv : FiniteRate.trips v) :
    (A v+B v)/6250 ≤ cost v (1/40) := by
  have hh := (finite_exact _).2 refined_enclosure.2 v hv
  unfold cost at *
  linarith only [hh]

/-- The cost is strictly positive on nonzero equivalence classes. -/
theorem one_fortieth {v : ℝ → ℝ} (hv : FiniteRate.trips v) (hn : ¬v =ᵐ[Relax.μ] 0) :
    0 < cost v (1/40) := by
  have hs : critical ≤ 1/40 := refined_enclosure.2.trans (by norm_num)
  exact lt_of_le_of_ne ((finite_exact _).2 hs v hv)
    (Ne.symm (mt (finite_zero hv hs).mp hn))

theorem finite_unequal {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    (∀ v, FiniteRate.trips v → 0 ≤ triangle v + η*A v + σ*B v) ↔ critical^2 ≤ η*σ := by
  rw [critical_eq,FiniteRate.product hη hσ]

theorem finite_sup :
    IsLUB FiniteRate.quotients (2*critical) ∧ 2*critical ∉ FiniteRate.quotients := by
  rw [critical_eq]
  exact ⟨FiniteRate.supremum,fun h => (FiniteRate.strict_upper h).false⟩

open Filter Topology

/-- A single continuous representative at the end of a positive-volume optimizer.
The leading coefficient for the magnitude of the signed root is universal. -/
theorem terminal_profile :
    ∃ (m : ℝ → Mix) (δ : ℝ) (z : ℝ → ℝ),
      Relax.Schedule (Real.sqrt 512) m ∧ 1/4000 ≤ Relax.B m ∧
      Relax.I m + critical*(Relax.A m+Relax.B m) = 0 ∧
      0 < δ ∧ ContinuousOn z (Icc (1-δ) 1) ∧
      (∀ᵐ t ∂Relax.μ, t ∈ Icc (1-δ) 1 → Clock.Single (m t) ∧
        Relax.Z m t = z t ∧ Relax.X m t = z t * |z t|) ∧
      2*(z 1)^4 = 3*Relax.B m ∧
      Tendsto (fun t => (|z 1| - |z t|)/(1-t)^(3/4:ℝ))
        (𝓝[<] 1) (𝓝 (1/(6*critical))) := by
  rw [critical_eq]
  obtain ⟨m,hm,hb,_,hz⟩ := Relax.attained
  obtain ⟨r,δ,C,z,_,he,hd,_,_,hc,h1,ha,_,_,ht⟩ := Clock.terminal hm (by linarith) hz
  refine ⟨m,δ,z,hm,hb,hz,hd,hc,ha,?_,?_⟩
  · rwa [h1]
  rwa [h1]

theorem cusp_interval :
    12500/1863 ≤ 1/(6*critical) ∧ 1/(6*critical) < 67766/10000 := by
  have hp : 0 < critical := by rw [critical_eq];exact strict_pos
  have hh : 0 < 6*critical := by positivity
  rw [le_div_iff₀ hh,div_lt_iff₀ hh]
  constructor <;> linarith only [refined_enclosure.1,refined_enclosure.2]

/-- At each nonzero global extremum, both signs have a uniform positive
allocation on an open interval modulo null sets. The slow side takes
more than half plus a quarter of the square root of three. -/
theorem turning_profile {m : ℝ → Mix} {M : ℝ} (hm : Relax.Schedule M m)
    (hb : 0 < Relax.B m) (hz : Relax.I m + critical*(Relax.A m+Relax.B m) = 0) :
    (∃ c, Choice.Turn (Relax.X m) c) ∧
    ∀ c, Choice.Turn (Relax.X m) c →
      ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ Ioo (c-r) (c+r) ⊆ Ioc (0:ℝ) 1 ∧
        ∀ᵐ t : ℝ, t ∈ Ioo (c-r) (c+r) →
          (m t).buy.d+(m t).sell.d = 1 ∧ e < (m t).buy.d ∧ e < (m t).sell.d ∧
          0 < (m t).buy.z ∧ 0 < (m t).sell.z ∧
          (Choice.Peak (Relax.X m) c →
            1/2+Real.sqrt 3/4 < (m t).buy.d ∧
            (7+4*Real.sqrt 3)*(m t).buy.z^2 < (m t).sell.z^2) ∧
          (Choice.Peak (-(Relax.X m)) c →
            1/2+Real.sqrt 3/4 < (m t).sell.d ∧
            (7+4*Real.sqrt 3)*(m t).sell.z^2 < (m t).buy.z^2) := by
  rw [critical_eq] at hz
  exact ⟨Choice.turn_exists hm hb hz,fun _ ht => Phase.dominance hm hz ht⟩

theorem continuous_means {m : ℝ → Mix} {M : ℝ} (hm : Relax.Schedule M m)
    (hz : Relax.I m + critical*(Relax.A m+Relax.B m) = 0) :
    ∀ f ∈ ({Relax.X m,Relax.Z m} : Set (ℝ → ℝ)),
      ContinuousOn (deriv (Strict.stock f)) (Ioo 0 1) ∧ f =ᵐ[Relax.μ] deriv (Strict.stock f) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (Strict.stock f) (deriv (Strict.stock f) t) t := by
  rw [critical_eq] at hz
  intro f hf
  simp only [mem_insert_iff,mem_singleton_iff] at hf
  rcases hf with rfl|rfl
  · exact (Phase.smooth hm hz).1
  exact (Phase.smooth hm hz).2

/-- The bound using the whole day is stronger than the local one. -/
theorem turning_stronger {m : ℝ → Mix} {M : ℝ} (hm : Relax.Schedule M m)
    (hb : 0 < Relax.B m) (hz : Relax.I m + critical*(Relax.A m+Relax.B m) = 0) :
    (∃ c, Choice.Turn (Relax.X m) c) ∧
    ∀ c, Choice.Turn (Relax.X m) c →
      ∃ r e : ℝ, 0 < r ∧ 0 < e ∧ Ioo (c-r) (c+r) ⊆ Ioc (0:ℝ) 1 ∧
        ∀ᵐ t : ℝ, t ∈ Ioo (c-r) (c+r) →
          (m t).buy.d+(m t).sell.d = 1 ∧ e < (m t).buy.d ∧ e < (m t).sell.d ∧
          0 < (m t).buy.z ∧ 0 < (m t).sell.z ∧
          (Choice.Peak (Relax.X m) c →
            16/17 < (m t).buy.d ∧
            16*(m t).buy.z^2 < (m t).sell.z^2) ∧
          (Choice.Peak (-(Relax.X m)) c →
            16/17 < (m t).sell.d ∧
            16*(m t).sell.z^2 < (m t).buy.z^2) := by
  rw [critical_eq] at hz
  exact ⟨Choice.turn_exists hm hb hz,fun _ ht => Whole.strong hm hb hz ht⟩

theorem global_pair {m : ℝ → Mix} {M : ℝ} (hm : Relax.Schedule M m)
    (hb : 0 < Relax.B m) (hz : Relax.I m + critical*(Relax.A m+Relax.B m) = 0) :
    Relax.A m = Relax.B m ∧ Relax.B m < 3/4 ∧
    (∀ t ∈ Ioc (0:ℝ) 1, Strict.future (Relax.X m) t ^ 2 < 0.613) ∧
    (∀ᵐ t ∂Relax.μ, 0 < (m t).buy.d → 0 < (m t).sell.d →
      0 < (m t).buy.z → 0 < (m t).sell.z →
        (m t).buy.z^2+(m t).sell.z^2 < 8 ∧
          (16*(m t).buy.z^2 < (m t).sell.z^2 ∨ 16*(m t).sell.z^2 < (m t).buy.z^2)) := by
  rw [critical_eq] at hz
  exact ⟨hm.optimal_scale hb hz.le,Whole.optimal_volume hm hb hz,
    fun _ ht => Whole.optimal_q hm hb hz ht,Whole.every_pair hm hb hz⟩

/-- A profitable finite-energy round trip at a fee of at least 0.0245
must have substantial variation in the absolute trading speed. -/
theorem concentration {v : ℝ → ℝ} {s : ℝ} (hv : FiniteRate.trips v)
    (hs : 0.0245 ≤ s) (hc : cost v s < 0) : 4*(B v)^2 < 3*A v :=
  Whole.concentration_fee hs hv.1 hv.2 hc

theorem variation_required {v : ℝ → ℝ} {s : ℝ} (hv : FiniteRate.trips v)
    (hs : 0.0245 ≤ s) (hc : cost v s < 0) :
    B v / Real.sqrt 3 < Real.sqrt (∫ t in (0:ℝ)..1, (|v t|-B v)^2) :=
  Whole.deviation hs hv.1 hv.2 hc

/-- All finite-energy rates with nearly maximal quotient exhibit many
adjacent bins with a common pair of narrow opposite speed bands. -/
theorem near_bins (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/20000 ∧ ∀ v, FiniteRate.trips v →
      -triangle v > 2*(critical-δ)*(Real.sqrt (A v)*Real.sqrt (B v)) →
      0 < Bins.benchmark v ∧ Bins.Site v (Bins.benchmark v) N ε δ := by
  rw [critical_eq]
  obtain ⟨δ,hδ,hd,h⟩ := Bins.uniform N hε
  exact ⟨δ,hδ,hd,fun _ hv hn => Bins.opportunity hv hn h⟩

/-- Uniform over ordinary profitable round trips, including unequal
positive fees. The third part gives continuous examples at every fee
in the indicated interval. -/
theorem critical_bins (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/20000 ∧
      (∀ v, FiniteRate.trips v → ∀ s, critical-δ ≤ s → cost v s < 0 →
        0 < Bins.benchmark v ∧ Bins.Site v (Bins.benchmark v) N ε δ) ∧
      (∀ v, FiniteRate.trips v → ∀ η σ : ℝ, 0 < η → 0 < σ → (critical-δ)^2 ≤ η*σ →
        triangle v + η*A v + σ*B v < 0 →
        0 < Bins.benchmark v ∧ Bins.Site v (Bins.benchmark v) N ε δ) ∧
      (∀ s, critical-δ ≤ s → s < critical →
        ∃ v, trip v ∧ cost v s < 0 ∧ Bins.Site v (Bins.benchmark v) N ε δ) := by
  obtain ⟨δ,hδ,hd,h⟩ := near_bins N hε
  have hc (v) (hv : FiniteRate.trips v) (s) (hs : critical-δ ≤ s) (hi : cost v s < 0) :
      0 < Bins.benchmark v ∧ Bins.Site v (Bins.benchmark v) N ε δ := by
    rw [critical_eq] at hs h
    exact h v hv (Bins.shared hd hs hi)
  refine ⟨δ,hδ,hd,hc,?_,?_⟩
  · intro v hv η σ he hf hg hi
    rw [critical_eq] at h hg
    exact h v hv (Bins.fees he hf hg hi)
  intro s hs ht
  obtain ⟨v,hv,hi⟩ := (profitable s).mpr ht
  exact ⟨v,hv,hi,(hc v ⟨FiniteRate.of_cont hv.1,hv.2⟩ s hs hi).2⟩

theorem fee_imbalance {v : ℝ → ℝ} (hv : FiniteRate.trips v)
    {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hc : triangle v + η*A v + σ*B v < 0) :
    (η*Bins.benchmark v-σ)^2 < 4*(critical^2-η*σ)*Bins.benchmark v := by
  rw [critical_eq]
  exact Bins.imbalance hv hη hσ hc

/-- Missing even one specified pattern of N strict signs, up to null
sets, forces a uniform loss relative to the sharp universal constant. -/
theorem word_gap (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/20000 ∧ ∀ v, FiniteRate.trips v → ¬Bins.Patterns v N →
      -triangle v ≤ 2*(critical-δ)*(Real.sqrt (A v)*Real.sqrt (B v)) ∧
      ∀ s, critical-δ ≤ s → 0 ≤ cost v s := by
  obtain ⟨δ,hδ,hd,h⟩ := near_bins N (show (0:ℝ) < 1 by norm_num)
  refine ⟨δ,hδ,hd,fun v hv hn => ⟨le_of_not_gt fun hi => hn (h v hv hi).2.patterns,?_⟩⟩
  intro s hs
  rw [critical_eq] at h hs
  exact le_of_not_gt fun hi => hn (h v hv (Bins.shared hd hs hi)).2.patterns

/-- For any fixed number of one-sided blocks, even the supremum in
this smaller class lies strictly below the unrestricted cutoff. -/
theorem block_gap (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/20000 ∧ ∀ v, FiniteRate.trips v → Bins.Blocks v M →
      ¬v =ᵐ[Relax.μ] 0 →
      -triangle v < 2*(critical-δ)*(Real.sqrt (A v)*Real.sqrt (B v)) ∧
      ∀ s, critical-δ ≤ s → 0 < cost v s := by
  obtain ⟨δ,hδ,hd,h⟩ := word_gap (M+1)
  refine ⟨δ/2,half_pos hδ,by linarith only [hd,hδ],fun v hv hm hn => ?_⟩
  obtain ⟨ha,hb⟩ := FiniteRate.nonzero hv.1 hn
  rw [←FiniteRate.A_energy] at ha
  rw [←FiniteRate.B_size] at hb
  obtain ⟨hq,hc⟩ := h v hv hm.missing
  constructor
  · exact hq.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hδ]) (by positivity))
  intro s hs
  have ht := hc (critical-δ) le_rfl
  have he := mul_lt_mul_of_pos_right (show critical-δ < s by linarith only [hs,hδ])
    (add_pos ha hb)
  unfold cost at ht ⊢
  linarith only [ht,he]


/-- Critical nonnegative common fee with at most M consecutive
one-sided blocks. Arbitrary speed variation and pauses are allowed. -/
noncomputable def blockFee (M : ℕ) := Rate.fee trip M

theorem block_fee_exact (M : ℕ) (s : ℝ) :
    (0 ≤ s ∧ ∀ v, trip v → Bins.Blocks v M → 0 ≤ cost v s) ↔ blockFee M ≤ s :=
  Rate.continuous_range.safe M s

theorem finite_block_fee (M : ℕ) (s : ℝ) :
    (0 ≤ s ∧ ∀ v, FiniteRate.trips v → Bins.Blocks v M → 0 ≤ cost v s) ↔ blockFee M ≤ s := by
  rw [blockFee,Rate.same]
  exact Rate.finite_range.safe M s

theorem block_profit (M : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∃ v, trip v ∧ Bins.Blocks v M ∧ cost v s < 0) ↔ s < blockFee M := by
  rw [←not_le,←block_fee_exact]
  simp only [hs,true_and,not_forall,exists_prop,not_le]

theorem block_product (M : ℕ) {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    (∀ v, FiniteRate.trips v → Bins.Blocks v M → 0 ≤ triangle v+η*A v+σ*B v) ↔
      (blockFee M)^2 ≤ η*σ := by
  rw [blockFee,Rate.same]
  exact Rate.fee_product Rate.finite_range M hη hσ

theorem block_basic : blockFee 1 = 0 ∧ Monotone blockFee :=
  ⟨Rate.one Rate.continuous_range,Rate.monotone Rate.continuous_range⟩

theorem block_mesh {n M : ℕ} (hn : 0 < n) (hM : 2*n ≤ M) :
    critical-blockFee M ≤ 2*F (2*(1/n)) := by
  rw [critical_eq]
  exact Rate.mesh_gap Rate.continuous_range hn hM

/-- Two-sided order. The positive lower constant is not evaluated. -/
theorem block_rate :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M →
      c/(M:ℝ)^(3/4:ℝ) ≤ critical-blockFee M ∧
      critical-blockFee M ≤ 11/(M:ℝ)^(3/4:ℝ) := by
  rw [critical_eq]
  obtain ⟨c,hc,h⟩ := Rate.sharp_order
  exact ⟨c,hc,h trip Rate.continuous_range⟩

/-- The lower estimate in sharp-quotient form, strengthened to
all prescribed sign words with null-set robustness. -/
theorem forced_words :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M →
      ∀ v, FiniteRate.trips v →
      -triangle v > 2*(critical-c/(M:ℝ)^(3/4:ℝ))*(Real.sqrt (A v)*Real.sqrt (B v)) →
        Bins.Patterns v M := by
  rw [critical_eq]
  obtain ⟨c,hc⟩ : ∃ c, Rate.GapBound c := Rate.scaled_gap
  exact ⟨c,hc.1,fun _ hM _ hv h => of_not_not fun hn =>
    (hc.quotient hM (Rate.missing_blocks hn) hv).not_gt h⟩

end Impact.Ritter

