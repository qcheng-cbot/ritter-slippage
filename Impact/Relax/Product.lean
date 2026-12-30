import Impact.Relax.Field
import Impact.Normalize
/-! The bilinear form is jointly continuous for the convergence of
bounded fields against indicators. The diagonal singularity only costs
the integral of the residual of the step minorant. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax


namespace Field
variable {a b : ℝ} {x y : ℝ → ℝ}

theorem ig_rect (hx : Field a x) (hy : Field b y) (c d : Cell)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (rect c d)) :
    Integrable (fun r => f r * (x r.1*y r.2)) (rect c d) := by
  have hm : Measurable (fun r : ℝ × ℝ => x r.1*y r.2) :=
    (hx.meas.comp measurable_fst).mul (hy.meas.comp measurable_snd)
  apply (hf.norm.mul_const (a*b)).mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  apply ae_of_all
  intro p
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (x _ * _),abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hx.bound _) (hy.bound _) (abs_nonneg _) hx.nn)
    (norm_nonneg _)

theorem ig_form (hx : Field a x) (hy : Field b y) (c d : Cell) :
    Integrable (integrand x y) (rect c d) := hx.ig_rect hy c d (kern_int c d)

theorem ig_res (hx : Field a x) (hy : Field b y) (c d : Cell) (l : ℝ) :
    Integrable (diffK l x y) (rect c d) := hx.ig_rect hy c d ((kern_int c d).sub (rect_const c d l))

theorem res_formula (hx : Field a x) (hy : Field b y) (c d : Cell) (l : ℝ) :
    res c d l x y = ∫ p, diffK l x y p ∂rect c d := by
  have hi := hx.ig_rect hy c d (rect_const c d l)
  simp only [diffK,sub_mul]
  change res c d l x y = ∫ p, integrand x y p - l * (x p.1 * y p.2) ∂rect c d
  rw [integral_sub (hx.ig_form hy c d) hi,integral_prod _ hi]
  simp only [integral_const_mul,integral_mul_const,res,form,integrand,Cell.mass]
  ring

theorem res_cap (hx : Field a x) (hy : Field b y) (c d : Cell) :
    |res c d (low c d) x y| ≤ (a*b)*res c d (low c d) (fun _ => 1) (fun _ => 1) := by
  rw [hx.res_formula hy, res_eq c d _ continuous_const continuous_const,←integral_const_mul]
  refine abs_integral_le_integral_abs.trans ?_
  apply integral_mono_ae (hx.ig_res hy c d _).abs
    ((diffK_int c d _ continuous_const continuous_const).const_mul _)
  unfold rect
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (c.meas.prod d.meas)] with p hp
  have hk : 0 ≤ kern p - low c d := sub_nonneg.mpr (low_le _ _ _ hp.1 _ hp.2)
  simp only [diffK,mul_one,abs_mul,abs_of_nonneg hk]
  rw [mul_comm (a*b)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hx.bound _) (hy.bound _) (abs_nonneg _) hx.nn) hk

variable {ι : Type} [Fintype ι] (p : Grid ι)

theorem sumL (hx : Field a x) (hy : Field b y) (d : Cell) :
    ∑ i, form (p.cell i) d x y = form unit d x y := by
  simp only [form,integral_prod _ (hx.ig_form hy _ _)]
  exact p.sum_mass _ (hx.ig_form hy unit d).integral_prod_left

theorem sumR (hx : Field a x) (hy : Field b y) (c : Cell) :
    ∑ i, form c (p.cell i) x y = form c unit x y := by
  simp only [form,integral_prod_symm _ (hx.ig_form hy _ _)]
  exact p.sum_mass _ (hx.ig_form hy c unit).integral_prod_right

theorem expand (hx : Field a x) (hy : Field b y) :
    form unit unit x y - p.small x y =
      ∑ i, ∑ j, res (p.cell i) (p.cell j) (low (p.cell i) (p.cell j)) x y := by
  simp only [res,Finset.sum_sub_distrib,sumR p hx hy,sumL p hx hy,Tiles.small]

theorem error {h : ℝ} (hp : p.Mesh h) (hx : Field a x) (hy : Field b y) :
    |form unit unit x y - p.small x y| ≤ a*b*F (2*h) := by
  have ho : Field 1 (fun _ => 1) := ⟨measurable_const,fun _ => by norm_num⟩
  have he : form unit unit (fun _ => 1) (fun _ => 1) -
      p.small (fun _ => 1) (fun _ => 1) ≤ F (2*h) := by
    have hh := p.err_form (x:=fun _ => 1) (y:=fun _ => 1) hp continuous_const continuous_const
    simp only [one_pow,Cell.mass_const,unit_len,mul_one] at hh
    exact (le_abs_self _).trans (by linarith only [hh])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_nonneg hx.nn hy.nn))
  rw [expand p hx hy,expand p ho ho]
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hx.res_cap hy _ _)

end Field

namespace Trace
variable {x y : ℝ → ℝ} {v z : ℕ → ℝ → ℝ}

theorem small {ι : Type} [Fintype ι] (p : Grid ι) (hv : Trace v x) (hz : Trace z y) :
    Tendsto (fun n => p.small (v n) (z n)) tailFilter (𝓝 (p.small x y)) :=
  tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    ((hv.mass (p.inside i)).const_mul _).mul (hz.mass (p.inside j))

theorem product {a b c d : ℝ} (hv : Trace v x) (hz : Trace z y)
    (hx : Field a x) (hy : Field b y) (hb : ∀ n, Field c (v n)) (hd : ∀ n, Field d (z n)) :
    Tendsto (fun n => form unit unit (v n) (z n)) tailFilter (𝓝 (form unit unit x y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun n => (a*b+c*d)*F (2*step n)) atTop (𝓝 0) := by
    simpa using F_lim.const_mul (a*b+c*d)
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  let p := equal (m+1) m.succ_pos
  have hp : p.Mesh (step m) := by simpa [step,p] using equal_mesh m.succ_pos
  filter_upwards [Metric.tendsto_nhds.mp (small p hv hz) _ (half_pos hε)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have hh := abs_sub_le (form unit unit (v n) (z n)) (p.small (v n) (z n)) (form unit unit x y)
  have he := abs_sub_le (p.small (v n) (z n)) (p.small x y) (form unit unit x y)
  rw [abs_sub_comm (p.small x y)] at he
  change (a*b+c*d)*F (2*step m) < ε/2 at hm
  linarith only [hh,he,hm,hn,Field.error p hp (hb n) (hd n),Field.error p hp hx hy]

end Trace
end Impact.Relax
