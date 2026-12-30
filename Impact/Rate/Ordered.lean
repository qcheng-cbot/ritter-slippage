import Impact.Rate.Corners
/-! A second window starts exactly where the first ends. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def ordered (p v : ℝ × ℝ) :=
  weight v.1 * (hit v.1 (v.2+v.1) p.1 * hit v.1 v.2 p.2)

theorem ordered_meas : Measurable (Function.uncurry ordered) :=
  (weight_meas.comp measurable_snd.fst).mul
    ((hit_meas measurable_snd.fst (measurable_snd.snd.add measurable_snd.fst) measurable_fst.fst).mul
      (hit_meas measurable_snd.fst measurable_snd.snd measurable_fst.snd))

theorem ordered_nn (p v : ℝ × ℝ) (hv : 0 < v.1) : 0 ≤ ordered p v :=
  mul_nonneg (Real.rpow_nonneg hv.le _) (mul_nonneg (hit_nonneg _ _ _) (hit_nonneg _ _ _))

theorem ordered_integral (p : ℝ × ℝ) :
    Integrable (ordered p) boxes ∧ (∫ v, ordered p v ∂boxes) = (16/5)*coeff*kern p := by
  have h0 (r t x : ℝ) : hit r (x+r) t = hit r x (t-r) := by
    simp only [hit,indicator,mem_Ioc,lt_sub_iff_add_lt,sub_le_iff_le_add]
  have h1 (r : ℝ) : Integrable (fun x => ordered p (r,x)) := by
    simp only [ordered,h0]
    exact (overlap r (p.1-r) p.2).1.const_mul _
  have he (r : ℝ) : (∫ x, ordered p (r,x)) = weight r * tent |p.1-p.2-r| r := by
    simp only [ordered,h0,integral_const_mul,(overlap r (p.1-r) p.2).2]
    rw [sub_right_comm]
  have hm : Measurable (ordered p) :=
    ordered_meas.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (ordered p) boxes := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall h1,?_⟩
    apply (ordered_weight (p.1-p.2)).1.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [←he]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (ordered_nn p (r,x) hr)).symm)
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [he]
  exact (ordered_weight _).2

theorem ordered_ig : Integrable (Function.uncurry ordered) (pairs.prod boxes) := by
  apply (integrable_prod_iff ordered_meas.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun p => (ordered_integral p).1,?_⟩
  apply ((kern_int unit unit).const_mul (16/5*coeff)).congr
  filter_upwards with p
  change (16/5)*coeff*kern p = ∫ v, ‖ordered p v‖ ∂boxes
  rw [←(ordered_integral p).2]
  have hc : ∀ᵐ v ∂boxes, 0 < v.1 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Eventually.of_forall fun _ => hr
  exact integral_congr_ae (hc.mono fun v hv => (Real.norm_of_nonneg (ordered_nn p v hv)).symm)

variable {f g : ℝ → ℝ}

def tandem (f g : ℝ → ℝ) (p v : ℝ × ℝ) := ordered p v * (f p.1 * g p.2)

theorem tandem_ig (h : Nice f) (k : Nice g) :
    Integrable (Function.uncurry (tandem f g)) (pairs.prod boxes) := by
  obtain ⟨C,hf⟩ := h
  obtain ⟨D,hg⟩ := k
  have hm : Measurable (Function.uncurry (tandem f g)) :=
    ordered_meas.mul ((hf.meas.comp measurable_fst.fst).mul (hg.meas.comp measurable_fst.snd))
  apply (ordered_ig.norm.mul_const (C*D)).mono' hm.aestronglyMeasurable
  filter_upwards with w
  obtain ⟨p,v⟩ := w
  simp only [Function.uncurry_apply_pair,tandem,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.bound _) (hg.bound _) (abs_nonneg _) hf.nn)
    (abs_nonneg _)

def adjacent (f g : ℝ → ℝ) (v : ℝ × ℝ) := weight v.1 *
  (box f v.1 (v.2+v.1) * box g v.1 v.2)

theorem tandem_inner (hf : Held f) (hg : Held g) (v : ℝ × ℝ) :
    (∫ p, tandem f g p v ∂pairs) = adjacent f g v := by
  let b := fun t => hit v.1 (v.2+v.1) t * f t
  let c := fun t => hit v.1 v.2 t * g t
  have he : (fun p => tandem f g p v) = fun p : ℝ × ℝ => weight v.1 * (b p.1*c p.2) := by
    ext p; unfold b c tandem ordered; ring
  rw [he,integral_const_mul,integral_prod_mul]
  unfold b c adjacent
  rw [hf.box_eq,hg.box_eq]

theorem ordered_form (hf : Held f) (hg : Held g) :
    Integrable (adjacent f g) boxes ∧
    (∫ v, adjacent f g v ∂boxes) = 16/5*coeff*form unit unit f g := by
  have hi := tandem_ig hf.nice hg.nice
  have he : adjacent f g = fun v => ∫ p, tandem f g p v ∂pairs :=
    funext fun v => (tandem_inner hf hg v).symm
  rw [he]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [←integral_integral_swap hi,form,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [tandem,integral_mul_const,(ordered_integral p).2,integrand,mul_assoc]

end Impact.Rate
