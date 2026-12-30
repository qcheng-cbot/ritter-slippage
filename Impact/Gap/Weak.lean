import Impact.Gap.Pair
/-!
Limits tested against continuous functions on [0,1]. It suffices to
use h = 1/(n+1). The test class is closed under finite linear combinations.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

structure Weak (f g : ℝ → ℝ) : Prop where
  cf : Continuous f
  ig : IntegrableOn g unit.dom
  lim : ∀ {v : ℝ → ℝ}, Continuous v →
    Tendsto (fun n => prodI (D (step n) f) v) atTop (𝓝 (prodI g v))

variable {f g a b : ℝ → ℝ}

theorem weak_of_bounded (hf : Continuous f) (hg : IntegrableOn g unit.dom)
    (hb : ∀ n, ∀ t ∈ unit.dom, 0 ≤ D (step n) f t ∧ D (step n) f t ≤ g t)
    (hl : ∀ t ∈ unit.dom, Tendsto (fun n => D (step n) f t) atTop (𝓝 (g t))) :
    Weak f g := by
  refine ⟨hf,hg,?_⟩
  intro v hv
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun n t => D (step n) f t * v t) (f:=fun t => g t * v t)
    (fun t => g t * |v t|) ?_ ?_ (Strict.mul_on _ hg hv.abs) ?_
  · exact Eventually.of_forall fun n =>
      (Strict.mul_on _ (D_int (step_pos n) hf) hv).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_restrict_mem unit.meas] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb n t ht).1]
    exact mul_le_mul_of_nonneg_right (hb n t ht).2 (abs_nonneg _)
  · filter_upwards [ae_restrict_mem unit.meas] with t ht
    exact (hl t ht).mul_const _

theorem prodI_add (hf : IntegrableOn f unit.dom) (ha : IntegrableOn a unit.dom)
    (hg : Continuous g) : prodI (fun t => f t+a t) g = prodI f g + prodI a g := by
  simp only [prodI,Cell.mass,add_mul,integral_add (Strict.mul_on _ hf hg) (Strict.mul_on _ ha hg)]

theorem prodI_scale (r : ℝ) (f g : ℝ → ℝ) :
    prodI (fun t => r*f t) g = r*prodI f g := by
  simp only [prodI,Cell.mass,mul_assoc,integral_const_mul]

theorem Weak.add (h : Weak f g) (k : Weak a b) :
    Weak (fun t => f t+a t) (fun t => g t+b t) := by
  refine ⟨h.cf.add k.cf,h.ig.add k.ig,?_⟩
  intro v hv
  have he (n : ℕ) : D (step n) (fun t => f t+a t) = fun t => D (step n) f t + D (step n) a t := by
    ext t
    unfold D Cell.mass
    simp only [mul_add,integral_add (wt_intL (step_pos n) t h.cf) (wt_intL (step_pos n) t k.cf)]
    ring
  simp only [he,prodI_add h.ig k.ig hv,prodI_add (D_int (step_pos _) h.cf)
    (D_int (step_pos _) k.cf) hv]
  exact (h.lim hv).add (k.lim hv)

theorem Weak.scale (h : Weak f g) (r : ℝ) :
    Weak (fun t => r*f t) (fun t => r*g t) := by
  refine ⟨continuous_const.mul h.cf,h.ig.const_mul _,?_⟩
  intro v hv
  have he (n : ℕ) : D (step n) (fun t => r*f t) = fun t => r*D (step n) f t := by
    ext t
    unfold D Cell.mass
    simp only [mul_left_comm (wt _ _) r,integral_const_mul]
    ring
  simp only [he,prodI_scale]
  exact (h.lim hv).const_mul _

theorem Weak.sub (h : Weak f g) (k : Weak a b) :
    Weak (fun t => f t-a t) (fun t => g t-b t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.scale (-1))

theorem Weak.right (h : Weak (flip f) (flip g)) (ha : Continuous a) :
    Tendsto (fun n => prodI (E (step n) f) a) atTop (𝓝 (prodI g a)) := by
  have he (n : ℕ) : prodI (E (step n) f) a = prodI (D (step n) (flip f)) (flip a) := by
    rw [flip_prod]
    congr 1
    ext t
    rw [flip,E_eq,sub_sub_cancel]
  simp only [he]
  rw [flip_prod g a]
  exact h.lim (by unfold flip;fun_prop)

theorem Weak.sum {ι : Type} [Fintype ι] {x y : ι → ℝ → ℝ} (h : ∀ i, Weak (x i) (y i)) :
    Weak (fun t => ∑ i, x i t) (fun t => ∑ i, y i t) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨continuous_const,unit.intg continuous_const,?_⟩
    intro v hv
    simp [D,prodI,Cell.mass]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Impact.Gap
