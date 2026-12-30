import Impact.Whole.Adjoint
import Impact.Finite.Results
/-! Pass the contraction to the square-integrable class using a
common truncation on the two inputs. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Strict Choice Relax FiniteRate
variable {x y v z : ℝ → ℝ}

def joint (x y : ℝ → ℝ) (n : ℕ) := {t : ℝ | |x t| ≤ n ∧ |y t| ≤ n}

theorem clipped (hx : Measurable x) (hy : Measurable y) (n : ℕ) :
    Nice ((joint x y n).indicator x) ∧ Nice ((joint x y n).indicator y) := by
  have hs : MeasurableSet (joint x y n) :=
    (measurableSet_le (continuous_abs.measurable.comp hx) measurable_const).inter (measurableSet_le (continuous_abs.measurable.comp hy) measurable_const)
  refine ⟨⟨n,hx.indicator hs,fun t => ?_⟩,⟨n,hy.indicator hs,fun t => ?_⟩⟩
  · by_cases h : t ∈ joint x y n
    · rw [indicator_of_mem h];exact h.1
    rw [indicator_of_notMem h,abs_zero];positivity
  by_cases h : t ∈ joint x y n
  · rw [indicator_of_mem h];exact h.2
  rw [indicator_of_notMem h,abs_zero];positivity

theorem fixed (t : ℝ) (x y : ℝ → ℝ) :
    ∀ᶠ n in atTop, t ∈ joint x y n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max |x t| |y t|)
  filter_upwards [eventually_ge_atTop k] with n hn
  have h := hk.le.trans (Nat.cast_le.mpr hn)
  exact max_le_iff.mp h

theorem measurable_contract (hx : Sq x) (hy : Sq y)
    (mx : Measurable x) (my : Measurable y) :
    0 ≤ Strict.energy (x-y) + 2*form unit unit x y := by
  let a (n : ℕ) := (joint x y n).indicator x
  let b (n : ℕ) := (joint x y n).indicator y
  have hg (n : ℕ) := clipped mx my n
  have ht : Tendsto (fun n => form unit unit (a n) (b n)) atTop (𝓝 (form unit unit x y)) := by
    apply tendsto_integral_of_dominated_convergence (fun p => ‖integrand x y p‖)
      (fun n => ((hg n).1.form_ig (hg n).2).aestronglyMeasurable) (absolute hx hy).norm
    · intro n
      apply ae_of_all
      intro p
      by_cases h1 : p.1 ∈ joint x y n
      · by_cases h2 : p.2 ∈ joint x y n
        · simp only [integrand,indicator_of_mem h1,indicator_of_mem h2,le_refl]
        simp only [integrand,indicator_of_notMem h2,mul_zero,norm_zero,norm_nonneg]
      simp only [integrand,indicator_of_notMem h1,zero_mul,mul_zero,norm_zero,norm_nonneg]
    apply ae_of_all
    intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [fixed p.1 x y,fixed p.2 x y] with n h1 h2
    simp only [integrand,indicator_of_mem h1,indicator_of_mem h2]
  apply ge_of_tendsto' ((ht.const_mul 2).const_add (Strict.energy (x-y)))
  intro n
  have hn := (hg n).1.sub (hg n).2
  refine (contract (hg n).1 (hg n).2).trans (add_le_add_right ?_ _)
  apply integral_mono (hn.power 2).ig (hx.sub hy).integrable_sq
  intro t
  by_cases hk : t ∈ joint x y n
  · simp only [indicator_of_mem hk,Pi.sub_apply,le_refl]
  simp only [indicator_of_notMem hk,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact sq_nonneg _

theorem contract_l2 (hx : Sq x) (hy : Sq y) :
    0 ≤ Strict.energy (x-y) + 2*form unit unit x y := by
  let u := hx.1.mk x
  let w := hy.1.mk y
  have ex : x =ᵐ[μ] u := hx.1.ae_eq_mk
  have ey : y =ᵐ[μ] w := hy.1.ae_eq_mk
  have hh : form unit unit x y = form unit unit u w := by
    apply integral_congr_ae
    have ha : (x ∘ Prod.fst) =ᵐ[μ.prod μ] (u ∘ Prod.fst) :=
      Measure.quasiMeasurePreserving_fst.ae_eq ex
    have hb : (y ∘ Prod.snd) =ᵐ[μ.prod μ] (w ∘ Prod.snd) :=
      Measure.quasiMeasurePreserving_snd.ae_eq ey
    filter_upwards [ha,hb] with p h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [integrand,integrand,h1,h2]
  rw [energy_eq (ex.sub ey),hh]
  exact measurable_contract (MemLp.ae_eq ex hx) (MemLp.ae_eq ey hy)
    hx.1.measurable_mk hy.1.measurable_mk


theorem future_l2 (hx : Sq x) : Sq (future x) := by
  have he : Integrable (future x) μ := by
    simpa only [one_mul] using (FiniteRate.backward hx (Whole.sq (Nice.const 1))).1
  apply MemLp.of_bound he.aestronglyMeasurable (Real.sqrt (2*Strict.energy x))
  filter_upwards [ae_restrict_mem unit.meas] with t ht
  rw [Real.norm_eq_abs,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (future_bound_sq hx ht)

theorem dissipation_l2 (hx : Sq x) :
    Strict.energy (future x) ≤ 2 * Gap.prodI x (future x) := by
  have hq := future_l2 hx
  have hu := contract_l2 hx (hx.sub hq)
  rw [(FiniteRate.backward hx (hx.sub hq)).2] at hu
  have ht : unit.mass (fun t => (x-future x) t*future x t) =
      Gap.prodI x (future x) - Strict.energy (future x) := by
    simp only [Pi.sub_apply,sub_mul,Gap.prodI,Strict.energy,pow_two]
    exact integral_sub (hx.integrable_mul hq) (hq.integrable_mul hq)
  rw [ht,sub_sub_cancel] at hu
  linarith only [hu]

end Impact.Whole

