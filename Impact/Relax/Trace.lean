import Impact.Relax.Weak
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
/-! Linear inequalities in the moments persist almost everywhere
under convergence against indicators. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax

namespace Trace
variable {a b : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem const (r : ℝ) : Trace (fun _ _ => r) (fun _ => r) :=
  ⟨fun _ => integrable_const _,measurable_const,integrable_const _,fun _ _ => tendsto_const_nhds⟩

theorem add (ha : Trace a f) (hb : Trace b g) :
    Trace (fun n t => a n t+b n t) (fun t => f t+g t) := by
  refine ⟨fun n => (ha.terms n).add (hb.terms n),ha.meas.add hb.meas,ha.ig.add hb.ig,?_⟩
  intro s hs
  have he (n : ℕ) : (∫ t in s, a n t+b n t ∂μ) = (∫ t in s, a n t ∂μ)+(∫ t in s, b n t ∂μ) :=
    integral_add (Integrable.integrableOn (ha.terms n)) (Integrable.integrableOn (hb.terms n))
  simp only [he,integral_add ha.ig.integrableOn hb.ig.integrableOn]
  exact (ha.lim s hs).add (hb.lim s hs)

theorem sub (ha : Trace a f) (hb : Trace b g) :
    Trace (fun n t => a n t-b n t) (fun t => f t-g t) := by
  refine ⟨fun n => (ha.terms n).sub (hb.terms n),ha.meas.sub hb.meas,ha.ig.sub hb.ig,?_⟩
  intro s hs
  have he (n : ℕ) : (∫ t in s, a n t-b n t ∂μ) = (∫ t in s, a n t ∂μ)-(∫ t in s, b n t ∂μ) :=
    integral_sub (Integrable.integrableOn (ha.terms n)) (Integrable.integrableOn (hb.terms n))
  simp only [he,integral_sub ha.ig.integrableOn hb.ig.integrableOn]
  exact (ha.lim s hs).sub (hb.lim s hs)

theorem scale (ha : Trace a f) (r : ℝ) :
    Trace (fun n t => r*a n t) (fun t => r*f t) := by
  refine ⟨fun n => (ha.terms n).const_mul _,measurable_const.mul ha.meas,ha.ig.const_mul _,?_⟩
  intro s hs
  simp only [integral_const_mul]
  exact (ha.lim s hs).const_mul r

theorem le (ha : Trace a f) (hb : Trace b g) (h : ∀ n t, a n t ≤ b n t) :
    ∀ᵐ t ∂μ, f t ≤ g t := by
  apply ae_le_of_forall_setIntegral_le ha.ig hb.ig
  intro s hs _
  apply le_of_tendsto_of_tendsto' (ha.lim s hs) (hb.lim s hs)
  exact fun n => integral_mono (Integrable.integrableOn (ha.terms n))
    (Integrable.integrableOn (hb.terms n)) (h n)

theorem mass (ha : Trace a f) {c : Cell} (hc : c.dom ⊆ unit.dom) :
    Tendsto (fun n => c.mass (a n)) tailFilter (𝓝 (c.mass f)) := by
  simpa only [μ,Cell.mass,Measure.restrict_restrict_of_subset hc] using ha.lim c.dom c.meas

theorem replace (ha : Trace a f) (e : f =ᵐ[μ] g) (h : Measurable g) :
    Trace a g := by
  refine ⟨ha.terms,h,ha.ig.congr e,?_⟩
  intro s hs
  rw [← integral_congr_ae (ae_restrict_of_ae (s:=s) e)]
  exact ha.lim s hs

end Trace

theorem ae_parameters {p : ℝ → ℝ → Prop} (hc : ∀ t, IsClosed {r | p t r})
    (h : ∀ r, ∀ᵐ t ∂μ, p t r) : ∀ᵐ t ∂μ, ∀ r, p t r := by
  have hq : ∀ᵐ t ∂μ, ∀ r : ℚ, p t r := ae_all_iff.mpr fun r => h r
  exact hq.mono fun t ht r => Rat.denseRange_cast.induction_on r (hc t) ht

end Impact.Relax
