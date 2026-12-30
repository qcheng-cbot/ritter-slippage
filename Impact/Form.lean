import Impact.Kernel
/-!
Bilinear form and rectangular residual. We prove the integrability needed
for Fubini, including on rectangles crossing the singular diagonal.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


abbrev rect (c d : Cell) := (volume.restrict c.dom).prod (volume.restrict d.dom)

def kern (p : ℝ × ℝ) := G (p.1 - p.2)

theorem kern_meas : Measurable kern :=
  G_meas.comp ((@measurable_fst ℝ ℝ _ _).sub measurable_snd)

theorem kern_row_abs (d : Cell) (t : ℝ) : (∫ u in d.dom, ‖kern (t,u)‖) = F (t-d.a) - F (t-d.b) := by
  simp only [kern,Real.norm_eq_abs, abs_of_nonneg (G_nn _)]
  exact row _ _

theorem kern_row_int (c d : Cell) : Integrable (fun x => ∫ y in d.dom, ‖kern (x,y)‖) (volume.restrict c.dom) := by
  simp only [kern_row_abs]
  exact c.intg (by fun_prop)

theorem kern_int (c d : Cell) : Integrable kern (rect c d) :=
  (integrable_prod_iff kern_meas.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall (fun t => G_intL d t), kern_row_int c d⟩
theorem rect_mul (c d : Cell) {f H : ℝ × ℝ → ℝ}
    (hf : Integrable f (rect c d)) (hH : Continuous H) :
    Integrable (fun p => f p * H p) (rect c d) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (c.closed ×ˢ d.closed)).exists_bound_of_continuousOn hH.continuousOn
  apply (hf.norm.mul_const C).mono' (hf.aestronglyMeasurable.mul hH.aestronglyMeasurable)
  unfold rect
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (c.meas.prod d.meas)] with p hp
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (hC p ⟨c.sub hp.1, d.sub hp.2⟩) (norm_nonneg _)

def integrand (x y : ℝ → ℝ) (p : ℝ × ℝ) := kern p * (x p.1 * y p.2)

theorem integrand_int (c d : Cell) {x y : ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Integrable (integrand x y) (rect c d) :=
  rect_mul c d (kern_int c d) (H:= fun p => x p.1 * y p.2) (by fun_prop)

def form (c d : Cell) (x y : ℝ → ℝ) := ∫ p, integrand x y p ∂rect c d

variable {x y : ℝ → ℝ} {ι : Type} [Fintype ι] {c d : Cell}

theorem form_eq (c d : Cell) (hx : Continuous x) (hy : Continuous y) :
    form c d x y = c.mass (fun t => x t * d.mass fun u => G (t-u) * y u) := by
  rw [form, integral_prod _ (integrand_int c d hx hy)]
  apply c.mass_congr
  intro t _
  rw [← d.mass_mul]
  apply d.mass_congr
  intro u _
  change G (t-u) * (x t * y u) = x t * (G (t-u) * y u)
  ring

theorem form_swap (c d : Cell) (hx : Continuous x) (hy : Continuous y) :
    form c d x y = d.mass (fun u => y u * c.mass fun t => G (t-u) * x t) := by
  rw [form, integral_prod_symm _ (integrand_int c d hx hy)]
  apply d.mass_congr
  intro u _
  rw [← c.mass_mul]
  apply c.mass_congr
  intro t _
  change G (t-u) * (x t * y u) = y u * (G (t-u) * x t)
  ring

theorem Tiles.sum_form_left (p : Tiles c ι) (d : Cell) (hx : Continuous x) (hy : Continuous y) :
    ∑ i, form (p.cell i) d x y = form c d x y := by
  simp only [form, integral_prod _ (integrand_int _ _ hx hy)]
  exact p.sum_mass _ (integrand_int c d hx hy).integral_prod_left

theorem Tiles.sum_form_right (p : Tiles d ι) (c : Cell) (hx : Continuous x) (hy : Continuous y) :
    ∑ i, form c (p.cell i) x y = form c d x y := by
  simp only [form, integral_prod_symm _ (integrand_int _ _ hx hy)]
  exact p.sum_mass _ (integrand_int c d hx hy).integral_prod_right

theorem form_const (c d : Cell) (r s : ℝ) :
    form c d (fun _ => r) (fun _ => s) = W c d * r * s := by
  rw [form_eq c d continuous_const continuous_const, W_row]
  simp only [Cell.mass,integral_mul_const,integral_const_mul]
  ring

def res (c d : Cell) (l : ℝ) (x y : ℝ → ℝ) := form c d x y - l * c.mass x * d.mass y
def diffK (l : ℝ) (x y : ℝ → ℝ) (p : ℝ × ℝ) := (kern p - l) * (x p.1 * y p.2)

theorem rect_const (c d : Cell) (l : ℝ) : Integrable (fun _ => l) (rect c d) := by
  apply (integrable_prod_iff aestronglyMeasurable_const).2
  exact ⟨Filter.Eventually.of_forall (fun _ => d.intg continuous_const), c.intg continuous_const⟩

theorem diffK_int (c d : Cell) (l : ℝ) (hx : Continuous x) (hy : Continuous y) :
    Integrable (diffK l x y) (rect c d) :=
  rect_mul c d ((kern_int c d).sub (rect_const c d l)) (H:=fun p => x p.1 * y p.2) (by fun_prop)

theorem res_eq (c d : Cell) (l : ℝ) (hx : Continuous x) (hy : Continuous y) :
    res c d l x y = ∫ p, diffK l x y p ∂rect c d := by
  have hi := rect_mul c d (rect_const c d l) (H:= fun p => x p.1 * y p.2) (by fun_prop)
  simp only [diffK,sub_mul]
  change res c d l x y = ∫ p, integrand x y p - l * (x p.1 * y p.2) ∂rect c d
  rw [integral_sub (integrand_int c d hx hy) hi,integral_prod _ hi]
  simp only [integral_const_mul,integral_mul_const, res, form, integrand, Cell.mass]
  ring

theorem res_abs (c d : Cell) (l : ℝ) (hl : ∀ t ∈ c.dom, ∀ u ∈ d.dom, l ≤ G (t-u))
    (hx : Continuous x) (hy : Continuous y) :
    2 * |res c d l x y| ≤
      res c d l (fun t => x t ^ 2) (fun _ => 1) +
      res c d l (fun _ => 1) (fun u => y u ^ 2) := by
  rw [res_eq c d l hx hy, res_eq c d l (hx.pow 2) continuous_const,
    res_eq c d l continuous_const (hy.pow 2),
    ← integral_add (diffK_int c d l (hx.pow 2) continuous_const)
      (diffK_int c d l continuous_const (hy.pow 2))]
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae ((diffK_int c d l hx hy).abs.const_mul _)
    ((diffK_int c d l (hx.pow 2) continuous_const).add
      (diffK_int c d l continuous_const (hy.pow 2)))
  unfold rect
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (c.meas.prod d.meas)] with p hp
  have hk : 0 ≤ kern p - l := sub_nonneg.mpr (hl _ hp.1 _ hp.2)
  simp only [Pi.add_apply,diffK,abs_mul,abs_of_nonneg hk,one_mul,mul_one]
  have h : 2 * (|x p.1| * |y p.2|) ≤ x p.1 ^ 2 + y p.2 ^ 2 := by
    nlinarith [sq_nonneg (|x p.1| - |y p.2|),sq_abs (x p.1),sq_abs (y p.2)]
  linarith [mul_le_mul_of_nonneg_left h hk]

end Impact
