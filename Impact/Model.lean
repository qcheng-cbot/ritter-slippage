import Impact.Estimate
/-!
The model of Ritter, in units T = λ = v* = 1 and with both slippages
equal to s. The last theorem connects the whole-line convention used
internally to continuous-on-[0,1] rates and the original triangular integral.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


def root (x : ℝ) := Real.sqrt x - Real.sqrt (-x)

@[fun_prop] theorem root_cont : Continuous root :=
  continuous_id.sqrt.sub continuous_id.neg.sqrt

theorem root_pos {x : ℝ} (h : 0 ≤ x) : root x = Real.sqrt x := by
  rw [root, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h),sub_zero]

theorem root_neg {x : ℝ} (h : x ≤ 0) : root x = -Real.sqrt (-x) := by
  rw [root, Real.sqrt_eq_zero_of_nonpos h,zero_sub]

theorem root_sq (x : ℝ) : (root x)^2 = |x| := by
  rcases le_total 0 x with h|h
  · rw [root_pos h, Real.sq_sqrt h, abs_of_nonneg h]
  · rw [root_neg h, neg_sq, Real.sq_sqrt (neg_nonneg.mpr h), abs_of_nonpos h]

theorem root_formula (x : ℝ) :
    root x = if 0 ≤ x then Real.sqrt x else -Real.sqrt (-x) := by
  split
  next h => exact root_pos h
  next h => exact root_neg (le_of_not_ge h)

def impact (v : ℝ → ℝ) := form unit unit v (fun t => root (v t))
def expense (v : ℝ → ℝ) :=
  unit.mass (fun t => v t ^ 2) + unit.mass (fun t => |v t|)

def Round (v : ℝ → ℝ) : Prop := Continuous v ∧ unit.mass v = 0
def Safe (s : ℝ) : Prop := 0 ≤ s ∧ ∀ v, Round v → 0 ≤ impact v + s * expense v

theorem expense_nn (v : ℝ → ℝ) : 0 ≤ expense v :=
  add_nonneg (unit.mass_nn fun _ _ => sq_nonneg _) (unit.mass_nn fun _ _ => abs_nonneg _)

theorem coarse {ι : Type} [Fintype ι] (p : Grid ι) {h : ℝ} (hp : p.Mesh h)
    {v : ℝ → ℝ} (hv : Continuous v) (X Z : ι → ℝ)
    (hX : ∀ i, (p.cell i).mass v = (p.cell i).len * X i)
    (hZ : ∀ i, (p.cell i).mass (fun t => root (v t)) = (p.cell i).len * Z i) :
    |impact v - p.mat X Z| ≤ F (2*h) * expense v := by
  simpa only [root_sq] using p.error hp hv (y:=fun t => root (v t)) (by fun_prop) X Z hX hZ

def triangle (v : ℝ → ℝ) := ∫ t in (0:ℝ)..1, v t *
    ∫ u in (0:ℝ)..t, (t-u) ^ (-1/4:ℝ) * (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))

/-- No negative-cost round trip under the original interval convention. -/
def RitterSafe (s : ℝ) : Prop := 0 ≤ s ∧ ∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) →
    (∫ t in (0:ℝ)..1, v t) = 0 →
    0 ≤ triangle v + s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|)

theorem impact_triangle {x v : ℝ → ℝ} (hx : Continuous x) (he : EqOn x v (Icc 0 1)) :
    impact x = triangle v := by
  rw [impact,form_eq _ _ hx (by fun_prop), Cell.mass_eq]
  apply intervalIntegral.integral_congr
  intro t ht
  change t ∈ uIcc (0:ℝ) 1 at ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [he ht]
  congr 1
  let f := fun u => G (t-u) * root (x u)
  have hi : IntegrableOn f unit.dom := by
    have hg : IntegrableOn (fun u => G (t-u)) unit.closed :=
      (integrableOn_Icc_iff_integrableOn_Ioc).2 (G_intL unit t)
    exact (hg.mul_continuousOn (g':=fun u => root (x u)) (by fun_prop)
      isCompact_Icc).mono_set unit.sub
  have hs : (∫ u in t..(1:ℝ), f u) = 0 := by
    rw [intervalIntegral.integral_of_le ht.2]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    dsimp only [f]
    rw [G_zero (sub_nonpos.mpr hu.1.le),zero_mul]
  have h0t : IntervalIntegrable f volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hi.mono_set (Ioc_subset_Ioc le_rfl ht.2))
  have ht1 : IntervalIntegrable f volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).2 (hi.mono_set (Ioc_subset_Ioc ht.1 le_rfl))
  change unit.mass f = _
  rw [unit.mass_eq, show unit.a = 0 from rfl, show unit.b = 1 from rfl,
    ← intervalIntegral.integral_add_adjacent_intervals h0t ht1, hs,add_zero]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  dsimp only [f,G]
  rw [posPow_of_nonneg _ (sub_nonneg.mpr hu.2),he ⟨hu.1,hu.2.trans ht.2⟩,root_formula]

theorem unit_eq {x v : ℝ → ℝ} (he : EqOn x v (Icc 0 1)) :
    unit.mass x = ∫ t in (0:ℝ)..1, v t := by
  rw [Cell.mass_eq]
  apply intervalIntegral.integral_congr
  change EqOn x v (uIcc 0 1)
  rwa [uIcc_of_le zero_le_one]

theorem expense_eq {x v : ℝ → ℝ} (he : EqOn x v (Icc 0 1)) : expense x =
    (∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t| :=
  congrArg₂ (· + ·) (unit_eq fun _ h => congrArg (· ^ 2) (he h))
    (unit_eq fun _ h => congrArg abs (he h))

theorem ritter_iff (s : ℝ) : RitterSafe s ↔ Safe s := by
  constructor
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun x ⟨hx,hz⟩ => ?_⟩
    have hu : EqOn x x (Icc 0 1) := fun _ _ => rfl
    rw [impact_triangle hx hu, expense_eq hu]
    exact h x hx.continuousOn ((unit_eq hu).symm.trans hz)
  · rintro ⟨hs,h⟩
    refine ⟨hs, fun v hv hz => ?_⟩
    let x := v ∘ fun t => max 0 (min 1 t)
    have hx : Continuous x := hv.comp_continuous (by fun_prop)
      (fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    have he : EqOn x v (Icc 0 1) := by
      intro t ht
      dsimp only [x,Function.comp]
      rw [min_eq_right ht.2,max_eq_right ht.1]
    rw [← impact_triangle hx he, ← expense_eq he]
    exact h x ⟨hx,(unit_eq he).trans hz⟩

end Impact
