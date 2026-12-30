import Impact.Gap.Graph
/-! Reduction of the nonlocal energy on the square to moments under
a finite decomposition of the density. Overlap is allowed. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def spread (a b x : ℝ → ℝ) (r : ℝ × ℝ) :=
  a r.1 * b r.2 * (w x r.1 - w x r.2)^2

theorem spread_int {a b x : ℝ → ℝ} (hx : Continuous x)
    (ha : IntegrableOn a unit.dom) (hb : IntegrableOn b unit.dom) :
    Integrable (spread a b x) (rect unit unit) :=
  rect_mul unit unit (ha.mul_prod hb)
    (H:=fun r => (w x r.1 - w x r.2)^2) (by fun_prop)

theorem spread_eq {a b x : ℝ → ℝ} (hx : Continuous x)
    (ha : IntegrableOn a unit.dom) (hb : IntegrableOn b unit.dom) :
    (∫ r, spread a b x r ∂rect unit unit) =
      V a x * R b + R a * V b x - 2 * U a x * U b x := by
  let Y := fun (g : ℝ → ℝ) t => g t * w x t
  let Z := fun (g : ℝ → ℝ) t => g t * (w x t)^2
  have ic := (Strict.mul_on _ ha ((w_cont hx).pow 2)).mul_prod hb
  have ie := ha.mul_prod (Strict.mul_on _ hb ((w_cont hx).pow 2))
  have iu := (Strict.mul_on _ ha (w_cont hx)).mul_prod (Strict.mul_on _ hb (w_cont hx))
  have e0 : spread a b x = fun r : ℝ × ℝ =>
      Z a r.1 * b r.2 + a r.1 * Z b r.2 - 2*(Y a r.1 * Y b r.2) := by
    ext r
    dsimp only [Y,Z,spread]
    ring
  rw [e0]
  refine (integral_sub (ic.add ie) (iu.const_mul 2)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ic ie,integral_const_mul]
  unfold V R U Cell.mass
  rw [mul_assoc 2]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (integral_prod_mul (Z a) b) (integral_prod_mul a (Z b)))
    (congrArg (fun z => 2*z) (integral_prod_mul (Y a) (Y b)))

variable {ι : Type} [Fintype ι] {p Y x : ℝ → ℝ} {a : ι → ℝ → ℝ} {C : ι → ι → ℝ}

def Edge (p : ℝ → ℝ) (a : ι → ℝ → ℝ) (C : ι → ι → ℝ) :=
  ∀ᶠ n in atTop, ∀ t ∈ unit.dom, ∀ u ∈ unit.dom,
    (∑ i, ∑ j, C i j * (a i t * a j u)) ≤ wt (step n) (t-u) * (d*q p t*leftP p u)

theorem Signal.charges {Z f g : ℝ → ℝ} (s : Signal p Y x)
    (ha : Split p a) (he : Edge p a C)
    (hs : Weak Y Z) (hl : Weak (leftP p) f) (hr : Weak (flip (q p)) (flip g)) :
    charge C (fun i => R (a i)) (fun i => U (a i) x) (fun i => V (a i) x)
      ≤ 70*prodI Z (cent Y) - ((175:ℝ)/4)*prodI f (mL p x) - ((105:ℝ)/4)*prodI g (mR p x) := by
  apply ge_of_tendsto (s.energy hs hl hr)
  filter_upwards [he] with n hn
  let g := fun (i j : ι) (r : ℝ × ℝ) => C i j * spread (a i) (a j) x r
  have ig (i j : ι) : Integrable (g i j) (rect unit unit) :=
    (spread_int s.cx (ha.ig i) (ha.ig j)).const_mul _
  have ig' (i : ι) : Integrable (fun r => ∑ j, g i j r) (rect unit unit) :=
    integrable_finset_sum _ fun j _ => ig i j
  have hh : charge C (fun i => R (a i)) (fun i => U (a i) x) (fun i => V (a i) x) =
      ∫ r, ∑ i, ∑ j, g i j r ∂rect unit unit := by
    rw [integral_finset_sum _ (fun i _ => ig' i)]
    unfold charge
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => ig i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [←spread_eq s.cx (ha.ig i) (ha.ig j), ←integral_const_mul]
  rw [hh]
  apply integral_mono_ae (integrable_finset_sum _ (fun i _ => ig' i)) (area_int _ _ (step_pos n) s.rem_cont)
  unfold rect
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (unit.meas.prod unit.meas)] with r hr
  have hu := mul_le_mul_of_nonneg_right (hn r.1 hr.1 r.2 hr.2)
    (sq_nonneg (w x r.1 - w x r.2))
  dsimp only [g,spread]
  simp only [←mul_assoc _ _ (_^2),← Finset.sum_mul]
  refine hu.trans ?_
  rw [mul_assoc _ (d*_ * _)]
  exact mul_le_mul_of_nonneg_left (s.rem_ge (unit.sub hr.1) (unit.sub hr.2)) (wt_nn (step_pos _) _)

end Impact.Gap
