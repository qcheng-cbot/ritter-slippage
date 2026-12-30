import Impact.Moving.Tents
/-! Duality between energy and averages. The sign of the input is free.
The panel kernel itself is integrable, so bounded data permit Fubini. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

structure Held (f : ℝ → ℝ) : Prop where
  nice : Nice f
  off : ∀ x ∉ unit.dom, f x = 0

def box (f : ℝ → ℝ) (r x : ℝ) := ∫ y in Ioc x (x+r), f y
def sq (f : ℝ → ℝ) := ∫ t, (f t)^2
def energy (f : ℝ → ℝ) := ∫ p, both p * (f p.1*f p.2) ∂pairs
def density (f : ℝ → ℝ) (r : ℝ) := weight r * sq (box f r)

variable {f : ℝ → ℝ}

theorem Held.ig (hf : Held f) : Integrable f := by
  exact (integrableOn_iff_integrable_of_support_subset (s:=unit.dom) (f:=f)
    (by intro t ht;by_contra h;exact ht (hf.off t h))).mp hf.nice.ig

theorem Held.box_eq (hf : Held f) (r x : ℝ) :
    (∫ t, hit r x t * f t ∂μ) = box f r x := by
  rw [μ,setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [hf.off t ht,mul_zero])]
  have he : (fun t => hit r x t * f t) = (Ioc x (x+r)).indicator f := by
    ext t;unfold hit indicator;split <;> simp
  rw [he,integral_indicator measurableSet_Ioc];rfl

def term (f : ℝ → ℝ) (p v : ℝ × ℝ) := panel p v * (f p.1 * f p.2)

theorem term_ig (h : Nice f) :
    Integrable (Function.uncurry (term f)) (pairs.prod boxes) := by
  obtain ⟨C,hf⟩ := h
  have hm : Measurable (Function.uncurry (term f)) :=
    panel_meas.mul ((hf.meas.comp measurable_fst.fst).mul (hf.meas.comp measurable_fst.snd))
  apply (panel_ig.norm.mul_const (C*C)).mono' hm.aestronglyMeasurable
  filter_upwards with w
  obtain ⟨p,v⟩ := w
  simp only [Function.uncurry_apply_pair,term,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.bound _) (hf.bound _) (abs_nonneg _) hf.nn)
    (abs_nonneg _)

theorem Held.integrate_pair (hf : Held f) (v : ℝ × ℝ) :
    (∫ p, term f p v ∂pairs) = weight v.1 * (box f v.1 v.2)^2 := by
  let b := fun t => hit v.1 v.2 t * f t
  have he : (fun p => term f p v) = fun p : ℝ × ℝ => weight v.1 * (b p.1*b p.2) := by
    ext p; unfold b term panel; ring
  rw [he,integral_const_mul,integral_prod_mul]
  unfold b
  rw [hf.box_eq,←pow_two]

theorem Held.transfer (hf : Held f) :
    Integrable (density f) posReal ∧ (∫ r, density f r ∂posReal) = 16/5 * energy f := by
  have hi := term_ig hf.nice
  have hj : Integrable (fun v => ∫ p, term f p v ∂pairs) boxes := hi.integral_prod_right
  have hr (r : ℝ) :
      (∫ x, ∫ p, term f p (r,x) ∂pairs) = density f r := by
    simp only [hf.integrate_pair,integral_const_mul,density,sq]
  constructor
  · have ht := hj.integral_prod_left
    simp only [hr] at ht
    exact ht
  rw [show (∫ r, density f r ∂posReal) =
      (∫ v, ∫ p, term f p v ∂pairs ∂boxes) by rw [integral_prod _ hj];simp only [hr]]
  rw [←integral_integral_swap hi,energy,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [away] with p hp
  simp only [term,integral_mul_const,(panel_integral hp).2,mul_assoc]

end Impact.Moving
