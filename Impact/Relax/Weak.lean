import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Impact.Basic
/-!
A fixed nonprincipal ultrafilter avoids simultaneous subsequence choices.
A bounded family in a real Hilbert space has a weak limit along it.
In L² this gives convergence of the mass on every measurable subset.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax

abbrev tailFilter : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))

theorem weak_limit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} {C : ℝ} (h : ∀ n, ‖v n‖ ≤ C) :
    ∃ x : E, ∀ y : E, Tendsto (fun n => inner ℝ (v n) y) tailFilter (𝓝 (inner ℝ x y)) := by
  have hl (y : E) : ∃ x : ℝ, |x| ≤ C*‖y‖ ∧
      Tendsto (fun n => inner ℝ (v n) y) tailFilter (𝓝 x) := by
    let u := Ultrafilter.of (atTop : Filter ℕ)
    obtain ⟨x,hx,he⟩ := isCompact_Icc.ultrafilter_le_nhds'
      (s:=Icc (-(C*‖y‖)) (C*‖y‖)) (u.map (fun n => inner ℝ (v n) y))
      (Ultrafilter.mem_map.mpr (show ∀ᶠ n in (↑u : Filter ℕ), inner ℝ (v n) y ∈ _ from
        Eventually.of_forall fun n => abs_le.mp ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)))))
    rw [Ultrafilter.coe_map] at he
    exact ⟨x,abs_le.mpr hx,he⟩
  choose val hb ht using hl
  let f : E →ₗ[ℝ] ℝ := {
    toFun := val
    map_add' := fun x y => by
      apply tendsto_nhds_unique (ht (x+y))
      simpa only [inner_add_right] using (ht x).add (ht y)
    map_smul' := fun c x => by
      apply tendsto_nhds_unique (ht (c • x))
      simpa only [RingHom.id_apply,smul_eq_mul,real_inner_smul_right] using (ht x).const_mul c }
  let g := f.mkContinuous C (fun x => by rw [Real.norm_eq_abs];exact hb x)
  obtain ⟨x,hx⟩ := (InnerProductSpace.toDual ℝ E).surjective g
  refine ⟨x,fun y => ?_⟩
  have he : inner ℝ x y = val y := congrArg (fun h : E →L[ℝ] ℝ => h y) hx
  rw [he]
  exact ht y

abbrev μ : Measure ℝ := volume.restrict unit.dom
instance finite_unit : IsFiniteMeasure μ := by
  unfold μ unit Cell.dom
  exact isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

structure Trace (v : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  terms : ∀ n, Integrable (v n) μ
  meas : Measurable f
  ig : Integrable f μ
  lim : ∀ s : Set ℝ, MeasurableSet s →
    Tendsto (fun n => ∫ t in s, v n t ∂μ) tailFilter (𝓝 (∫ t in s, f t ∂μ))

theorem trace_exists {v : ℕ → ℝ → ℝ} {C : ℝ}
    (hv : ∀ n, Measurable (v n)) (h : ∀ n t, |v n t| ≤ C) :
    ∃ f, Trace v f := by
  have hp (n : ℕ) : MemLp (v n) 2 μ := MemLp.of_bound (hv n).aestronglyMeasurable C
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact h n t)
  let w := fun n => (hp n).toLp (v n)
  have hc : MemLp (fun _ => C) 2 μ := memLp_const C
  have he (n : ℕ) : ‖w n‖ ≤ ‖hc.toLp (fun _ => C)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(hp n).coeFn_toLp,hc.coeFn_toLp] with t h1 h2
    dsimp only [w]
    rw [h1,h2,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (h n t).trans (le_abs_self _)
  obtain ⟨x,hx⟩ := weak_limit he
  refine ⟨x,⟨fun n => (hp n).integrable (by norm_num),(Lp.stronglyMeasurable x).measurable,(Lp.memLp x).integrable (by norm_num),?_⟩⟩
  intro s hs
  let y := indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ)
  have hi (u : Lp ℝ 2 μ) : inner ℝ u y = ∫ t in s, u t ∂μ := by
    rw [real_inner_comm]
    dsimp only [y]
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]
    simp
  have ht := hx y
  simp only [hi] at ht
  refine ht.congr (fun n => ?_)
  exact integral_congr_ae (ae_restrict_of_ae (hp n).coeFn_toLp)

end Impact.Relax
