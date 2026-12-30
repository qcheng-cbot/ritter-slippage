import Impact

/-! A few worked consequences in the original model. -/
open Impact

example : ∃ v, Ritter.trip v ∧ Ritter.cost v (23/1000) < 0 := by
  rw [Ritter.profitable]
  linarith only [Ritter.enclosure.1]

example : ∀ v, Ritter.trip v → 0 ≤ Ritter.cost v (1/40) := by
  rw [Ritter.exact]
  linarith only [Ritter.enclosure.2]

example (v : ℝ → ℝ) (hv : Ritter.trip v) (hn : Ritter.nonzero v) :
    0 < Ritter.cost v (1/40) := by
  have ⟨ha,hb⟩ := Ritter.pos hv hn
  have hc : Ritter.critical ≤ 1/40 := by linarith only [Ritter.enclosure.2]
  have hh := Ritter.strict_at_cut hv hn
  unfold Ritter.cost at hh ⊢
  linarith only [hh, mul_le_mul_of_nonneg_right hc (add_pos ha hb).le]

example : (24594412/1000000000 : ℝ)^2 < Ritter.critical^2 ∧
    Ritter.critical^2 ≤ (2484/100000 : ℝ)^2 := by
  have hl : 0 ≤ Ritter.critical := by linarith only [Ritter.enclosure.1]
  exact ⟨pow_lt_pow_left₀ Ritter.enclosure.1 (by norm_num) (by decide),
    pow_le_pow_left₀ hl Ritter.enclosure.2 _⟩

example : Ritter.permitted (1/100) (9/100) := by
  rw [Ritter.unequal (by norm_num) (by norm_num)]
  have hl : 0 ≤ Ritter.critical := by linarith only [Ritter.enclosure.1]
  have hh := pow_le_pow_left₀ hl Ritter.enclosure.2 2
  linarith only [hh]

example : (4075:ℚ) * (2484/100000 - 2459460426199/100000000000000) ≤ 1 ∧
    1 < (4076:ℚ) * (2484/100000 - 2459460426199/100000000000000) := by norm_num


open MeasureTheory Set

-- Changing one time point cannot force strict positivity. In the enlarged
-- theorem, nonzero means nonzero as an almost-everywhere class.
example :
    ∃ v : ℝ → ℝ, FiniteRate.trips v ∧ Ritter.nonzero v ∧
      Ritter.cost v Ritter.critical = 0 := by
  let v := ({(1/2:ℝ)} : Set ℝ).indicator (fun _ => (1:ℝ))
  have hz : v =ᵐ[Relax.μ] 0 := by
    apply ae_restrict_of_ae
    have hh : ∀ᵐ t : ℝ, t ≠ 1/2 := by rw [ae_iff];simp
    filter_upwards [hh] with t ht
    exact indicator_of_notMem (show t ∉ ({(1/2:ℝ)} : Set ℝ) from ht) _
  have hq : FiniteRate.trips v := by
    refine ⟨MemLp.ae_eq hz.symm (MemLp.zero),?_⟩
    exact (unit.mass_eq v).symm.trans ((integral_congr_ae hz).trans (by simp))
  exact ⟨v,hq,⟨1/2,by norm_num,by simp [v]⟩,(Ritter.finite_zero hq le_rfl).mpr hz⟩

example : ∀ v, FiniteRate.trips v → ¬ v =ᵐ[Relax.μ] 0 →
    0 < Ritter.cost v (1/40) := by
  intro v hv hn
  exact FiniteRate.strict (by rw [←Ritter.critical_eq];linarith only [Ritter.enclosure.2])
    hv.1 hv.2 hn


-- A fee strictly between the old and new upper certificates.
example : ∀ v, FiniteRate.trips v → ¬ v =ᵐ[Relax.μ] 0 →
    0 < Ritter.cost v (294/10000) := by
  intro v hv hn
  exact FiniteRate.strict (by rw [←Ritter.critical_eq];linarith only [Ritter.enclosure.2])
    hv.1 hv.2 hn

example : (933:ℝ)/1000 < 1/2+Real.sqrt 3/4 ∧
    (13928:ℝ)/1000 < 7+4*Real.sqrt 3 := by
  have he := Phase.majority_lower
  unfold Phase.majority at he
  exact ⟨he,by linarith only [he]⟩


-- The equality case and sharp rate under a restriction on sign changes.
example (M : ℕ) {v : ℝ → ℝ} (hv : FiniteRate.trips v)
    (hb : Bins.Blocks v M) : 0 ≤ Ritter.cost v (Ritter.blockFee M) :=
  ((Ritter.finite_block_fee _ _).mpr le_rfl).2 v hv hb

example (M : ℕ) (hM : 0 < M) : Ritter.blockFee M < Ritter.critical := by
  obtain ⟨c,hc,h⟩ := Ritter.block_rate
  have hp : 0 < c/(M:ℝ)^(3/4:ℝ) := by positivity
  exact sub_pos.mp (hp.trans_le (h M hM).1)

example (M : ℕ) (hM : 0 < M) (s : ℝ) (hs : 0 ≤ s)
    (h : s + 11/(M:ℝ)^(3/4:ℝ) < Ritter.critical) :
    ∃ v, Ritter.trip v ∧ Bins.Blocks v M ∧ Ritter.cost v s < 0 := by
  obtain ⟨_,_,hu⟩ := Ritter.block_rate
  rw [Ritter.block_profit M hs]
  linarith only [h,(hu _ hM).2]

example (M : ℕ) (η σ : ℝ) (hη : 0 < η) (hσ : 0 < σ)
    (he : η*σ = (Ritter.blockFee M)^2) (v : ℝ → ℝ)
    (hv : FiniteRate.trips v) (hb : Bins.Blocks v M) :
    0 ≤ triangle v+η*Ritter.A v+σ*Ritter.B v :=
  (Ritter.block_product M hη hσ).mpr he.ge v hv hb

example : ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M →
    ∀ v, FiniteRate.trips v →
      -triangle v > 2*(Ritter.critical-c/(M:ℝ)^(3/4:ℝ))*
        (Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v)) →
      Bins.Patterns v M := Ritter.forced_words


example : (0.02459460426199:ℝ) < Ritter.critical ∧ Ritter.critical ≤ 0.02484 := by
  constructor
  · linarith only [Ritter.refined_enclosure.1]
  · linarith only [Ritter.refined_enclosure.2]

example : Ritter.trip Fine.path ∧ Ritter.cost Fine.path 0.02459460426 < -0.0000000000006 := by
  convert Ritter.refined_margin using 2 <;> norm_num

example {v : ℝ → ℝ} (hv : FiniteRate.trips v) :
    (Ritter.A v+Ritter.B v)/6250 ≤ Ritter.cost v 0.025 := by
  convert Ritter.reserve40 hv using 2
  norm_num

example : Ritter.critical < 1/40 := Ritter.refined_enclosure.2.trans_lt (by norm_num)

example {v : ℝ → ℝ} (hv : FiniteRate.trips v) :
    661/225000 * (Ritter.A v + Ritter.B v) ≤ Ritter.cost v (1/36) :=
  Ritter.reserve hv

example : (0.02484:ℚ) - 0.02459460426199 = 0.00024539573801 ∧
    1367.9689 < ((0.3567:ℚ) - 0.02100625) / (0.02484 - 0.02459460426199) ∧
    ((0.3567:ℚ) - 0.02100625) / (0.02484 - 0.02459460426199) < 1367.9690 := by
  norm_num

example : (6.688:ℝ) < 1/(6*Ritter.critical) ∧ 1/(6*Ritter.critical) < 6.7766 := by
  have lo := Ritter.refined_enclosure.1
  have hi := Ritter.refined_enclosure.2
  have hp : 0 < 6*Ritter.critical := by linarith only [lo]
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [lo,hi]
