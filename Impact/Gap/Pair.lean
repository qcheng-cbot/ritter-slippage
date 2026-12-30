import Impact.Gap.Smooth
/-!
The bilinear form for the regularized derivative. The diagonal term
will cancel in a difference of three such forms.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def area (c e : Cell) (h : ℝ) (A : ℝ × ℝ → ℝ) :=
  ∫ r, wt h (r.1-r.2)*A r ∂rect c e

theorem area_int (c e : Cell) {h : ℝ} (hh : 0 < h) {A : ℝ × ℝ → ℝ} (ha : Continuous A) :
    Integrable (fun r => wt h (r.1-r.2)*A r) (rect c e) := by
  apply rect_mul _ _ _ ha
  have he : (fun r : ℝ × ℝ => wt h (r.1-r.2)) =
      {r : ℝ × ℝ | r.2 ≤ r.1}.indicator (fun r => slope h (r.1-r.2)) := by
    ext r
    simp [wt,Set.indicator,sub_nonneg]
  rw [he]
  have hi : Integrable (fun _ : ℝ × ℝ => (1:ℝ)) (rect c e) := by
    unfold rect Cell.dom
    exact integrable_const _
  apply Integrable.indicator _ (measurableSet_le measurable_snd measurable_fst)
  simpa only [one_mul] using rect_mul c e hi
    ((slope_cont hh).comp (continuous_fst.sub continuous_snd))

variable {x y : ℝ → ℝ} {h : ℝ}

def diag (h : ℝ) (x y : ℝ → ℝ) :=
  ell h * prodI x y - area unit unit h (fun r => x r.1 * y r.2)

theorem aux_L (hh : 0 < h) (hx : Continuous x) (hy : Continuous y) :
    IntegrableOn (fun t => x t * unit.mass fun u => wt h (t-u)*y u) unit.dom := by
  have ha := area_int unit unit hh (A:=fun r => x r.1*y r.2) (by fun_prop)
  have he : (fun t => x t * unit.mass fun u => wt h (t-u)*y u) =
      (fun t => ∫ u in unit.dom, wt h (t-u)*(x t*y u)) := by
    ext t
    rw [← Cell.mass_mul]
    apply unit.mass_congr
    intro u _
    dsimp only
    ring
  rw [he]
  exact ha.integral_prod_left

theorem D_int (hh : 0 < h) (hy : Continuous y) : IntegrableOn (D h y) unit.dom := by
  simpa only [one_mul] using ((unit.intg hy).const_mul (ell h)).sub
    (aux_L (x:=fun _ => 1) hh continuous_const hy)

theorem prod_comm (x y : ℝ → ℝ) : prodI x y = prodI y x := by
  simp only [prodI,mul_comm]

theorem diag_L (hh : 0 < h) (hx : Continuous x) (hy : Continuous y) :
    diag h x y = prodI (D h y) x := by
  rw [prod_comm (D h y),diag,prodI,prodI,area,integral_prod _
    (area_int unit unit hh (A:=fun r => x r.1*y r.2) (by fun_prop))]
  change ell h * unit.mass (fun t => x t*y t) -
      unit.mass (fun t => ∫ u in unit.dom, wt h (t-u)*(x t*y u)) = _
  have he : (fun t => ∫ u in unit.dom, wt h (t-u)*(x t*y u)) =
      (fun t => x t * unit.mass fun u => wt h (t-u)*y u) := by
    ext t
    rw [← Cell.mass_mul]
    apply unit.mass_congr
    intro u _
    dsimp only
    ring
  rw [he,←Cell.mass_mul]
  refine (integral_sub ((unit.intg (hx.mul hy)).const_mul (ell h)) (aux_L hh hx hy)).symm.trans ?_
  apply unit.mass_congr
  intro t _
  simp only [D]
  ring

theorem diag_R (hh : 0 < h) (hx : Continuous x) (hy : Continuous y) :
    diag h x y = prodI (E h x) y := by
  have ha := area_int unit unit hh (A:=fun r => x r.1*y r.2) (by fun_prop)
  rw [diag,prodI,prodI,area,integral_prod_symm _ ha,← Cell.mass_mul]
  unfold Cell.mass
  rw [←integral_sub ((unit.intg (hx.mul hy)).const_mul _) ha.integral_prod_right]
  apply unit.mass_congr
  intro u _
  simp only [E]
  rw [sub_mul]
  congr 1
  · ring
  · rw [mul_comm,←Cell.mass_mul]
    apply unit.mass_congr
    intro t _
    dsimp only
    ring

theorem flip_prod (x y : ℝ → ℝ) : prodI x y = prodI (flip x) (flip y) := by
  simp only [prodI,Cell.mass_eq,flip,show unit.a = 0 from rfl,show unit.b = 1 from rfl]
  have he := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) (fun t => x t*y t) 1
  rw [sub_self,sub_zero] at he
  exact he.symm

end Impact.Gap
