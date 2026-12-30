import Impact.Rate.Upper
/-! Continuity of cost under pointwise convergence with a common
finite-energy majorant. This also applies to unbounded strategies. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax
open Strict FiniteRate

structure Dominated (v : ℝ → ℝ) (x : ℕ → ℝ → ℝ) (w : ℝ → ℝ) : Prop where
  sq : Sq w
  terms : ∀ n, Sq (x n)
  bound : ∀ n t, |x n t| ≤ w t
  limit : ∀ᵐ t ∂μ, Tendsto (fun n => x n t) atTop (𝓝 (v t))

variable {v w : ℝ → ℝ} {x : ℕ → ℝ → ℝ}

theorem nice_sq (hv : Nice v) : Sq v := by
  obtain ⟨C,h⟩ := hv
  exact MemLp.of_bound h.meas.aestronglyMeasurable C
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs];exact h.bound _)

theorem Dominated.nn (h : Dominated v x w) (t : ℝ) : 0 ≤ w t :=
  (abs_nonneg _).trans (h.bound 0 t)

theorem Dominated.mass (h : Dominated v x w) :
    Tendsto (fun n => unit.mass (x n)) atTop (𝓝 (unit.mass v)) :=
  tendsto_integral_of_dominated_convergence w (fun n => (h.terms n).1) (integr h.sq)
    (fun n => Eventually.of_forall fun t => by rw [Real.norm_eq_abs];exact h.bound _ _) h.limit

theorem Dominated.size (h : Dominated v x w) :
    Tendsto (fun n => Strict.size (x n)) atTop (𝓝 (Strict.size v)) := by
  apply tendsto_integral_of_dominated_convergence (F:=fun n t => |x n t|) w
    (fun n => (integr (h.terms n)).abs.aestronglyMeasurable) (integr h.sq)
  · exact fun n => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_abs];exact h.bound n t
  exact h.limit.mono fun _ hu => hu.abs

theorem Dominated.cost (h : Dominated v x w) :
    Tendsto (fun n => Strict.energy (x n)) atTop (𝓝 (Strict.energy v)) := by
  apply tendsto_integral_of_dominated_convergence (F:=fun n t => x n t^2)
    (fun t => w t^2) (fun n => (h.terms n).integrable_sq.aestronglyMeasurable) h.sq.integrable_sq
  · exact fun n => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h.bound n t) _
  exact h.limit.mono fun _ hu => hu.pow _

theorem Dominated.drive_bound (h : Dominated v x w) (n : ℕ) (t : ℝ) :
    |drive (x n) t| ≤ |drive w t| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,sq_abs,drive,drive,root_sq,root_sq,abs_of_nonneg (h.nn _)]
  exact h.bound _ _

theorem Dominated.form (h : Dominated v x w) :
    Tendsto (fun n => impact (x n)) atTop (𝓝 (impact v)) := by
  have hi := absolute h.sq (signed h.sq)
  apply tendsto_integral_of_dominated_convergence
    (F:=fun n => integrand (x n) (drive (x n))) (f:=integrand v (drive v))
    (fun p => |integrand w (drive w) p|)
    (fun n => (absolute (h.terms n) (signed (h.terms n))).aestronglyMeasurable) hi.abs
  · intro n
    filter_upwards with p
    simp only [Real.norm_eq_abs,integrand,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((h.bound n _).trans (le_abs_self _))
      (h.drive_bound n _) (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.limit,
    Measure.quasiMeasurePreserving_snd.ae h.limit] with p hx hy
  exact (hx.mul ((root_cont.tendsto _).comp hy)).const_mul (kern p)

theorem Dominated.value (h : Dominated v x w) (s : ℝ) :
    Tendsto (fun n => Strict.value (x n) s) atTop (𝓝 (Strict.value v s)) :=
  h.form.add ((h.cost.add h.size).const_mul s)

end Impact.Rate

