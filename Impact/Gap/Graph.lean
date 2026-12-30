import Impact.Gap.Energy
/-!
A finite-dimensional positivity certificate. The entries C are directed.
The rank-one correction is legitimate because of the weighted centering
estimate. No inverse of an integral or a matrix enters the statement.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

variable {ι : Type} [Fintype ι]

def Edges (C : ι → ι → ℝ) (i j : ι) := C i j + C j i
def Positive (T : ι → ℝ) (C : ι → ι → ℝ) (k : ℝ) :=
  ∀ u : ι → ℝ, (∑ i, ∑ j, Edges C i j*u i*u j) ≤ (∑ i, T i*u i^2) + k*(∑ i, u i)^2

def charge (C : ι → ι → ℝ) (R U V : ι → ℝ) :=
  ∑ i, ∑ j, C i j * (V i * R j + R i * V j - 2 * U i * U j)

theorem transpose_sum (C : ι → ι → ℝ) (a b : ι → ℝ) :
    ∑ i, ∑ j, C i j * b i * a j = ∑ i, ∑ j, C j i * a i * b j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem charge_eq (C : ι → ι → ℝ) (R U V : ι → ℝ) :
    charge C R U V = (∑ i, (∑ j, Edges C i j * R j) * V i) -
      ∑ i, ∑ j, Edges C i j * U i * U j := by
  have he : charge C R U V =
      (∑ i, ∑ j, C i j * V i * R j) + (∑ i, ∑ j, C i j * R i * V j) -
      ((∑ i, ∑ j, C i j * U i * U j) + (∑ i, ∑ j, C i j * U i * U j)) := by
    simp only [charge,← Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,transpose_sum C V R]
  conv_lhs =>
    rhs
    rhs
    rw [transpose_sum C U U]
  simp only [Edges,add_mul,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

structure Graph (R H T : ι → ℝ) (C : ι → ι → ℝ) (k : ℝ) : Prop where
  nonneg : 0 ≤ k
  tn : ∀ i, 0 ≤ T i
  row : ∀ i, T i * R i + k * eps * (∑ j, R j) ≤ H i + ∑ j, Edges C i j * R j
  pos : Positive T C k

theorem Graph.bound {R H T : ι → ℝ} {C : ι → ι → ℝ} {k : ℝ}
    (h : Graph R H T C k) (U V : ι → ℝ)
    (hv : ∀ i, 0 ≤ V i) (h2 : ∀ i, U i^2 ≤ V i*R i)
    (hm : (∑ i, U i)^2 ≤ eps * (∑ i, R i) * ∑ i, V i) :
    0 ≤ (∑ i, H i * V i) + charge C R U V := by
  rw [charge_eq]
  have he : (∑ i, T i*U i^2) + k * (eps * (∑ i, R i) * ∑ i, V i) ≤
      (∑ i, H i*V i) + ∑ i, (∑ j, Edges C i j * R j)*V i := by
    rw [←mul_assoc k,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (h2 i) (h.tn i),
      mul_le_mul_of_nonneg_right (h.row i) (hv i)]
  linarith only [h.pos U,he,mul_le_mul_of_nonneg_left hm h.nonneg]

def R (a : ℝ → ℝ) := unit.mass a
def U (a x : ℝ → ℝ) := unit.mass (fun t => a t * w x t)
def V (a x : ℝ → ℝ) := unit.mass (fun t => a t * (w x t)^2)

variable {p Y x : ℝ → ℝ} {a : ι → ℝ → ℝ}

structure Split (p : ℝ → ℝ) (a : ι → ℝ → ℝ) : Prop where
  ig : ∀ i, IntegrableOn (a i) unit.dom
  nn : ∀ i, ∀ t ∈ unit.dom, 0 ≤ a i t
  total : ∀ t ∈ unit.dom, ∑ i, a i t = rho p t

theorem Split.total_mass (h : Split p a) : ∑ i, R (a i) = unit.mass (rho p) := by
  unfold R Cell.mass
  rw [← integral_finset_sum _ (fun i _ => h.ig i)]
  exact unit.mass_congr h.total

theorem Split.total_prod (h : Split p a) {f : ℝ → ℝ} (hf : Continuous f) :
    ∑ i, prodI (a i) f = prodI (rho p) f := by
  unfold prodI Cell.mass
  rw [← integral_finset_sum _ (fun i _ => Strict.mul_on _ (h.ig i) hf)]
  have e : ∀ t ∈ unit.dom, ∑ i, a i t*f t = rho p t*f t := fun t ht =>
    by rw [←Finset.sum_mul,h.total t ht]
  exact unit.mass_congr e

theorem Split.V_nn (h : Split p a) (i : ι) (x : ℝ → ℝ) : 0 ≤ V (a i) x :=
  unit.mass_nn fun _ ht => mul_nonneg (h.nn i _ ht) (sq_nonneg _)

theorem Split.variance (h : Split p a) (i : ι) (hx : Continuous x) (b : ℝ) :
    2*b * U (a i) x - b^2 * R (a i) ≤ V (a i) x := by
  have hr := h.ig i
  have hw := w_cont hx
  unfold U R V Cell.mass
  rw [←integral_const_mul,←integral_const_mul,
    ← integral_sub ((Strict.mul_on unit hr hw).const_mul _) (hr.const_mul _)]
  apply setIntegral_mono_on (((Strict.mul_on unit hr hw).const_mul _).sub (hr.const_mul _))
    (Strict.mul_on unit hr (hw.pow 2)) unit.meas
  intro t ht
  simp only [Pi.sub_apply]
  linarith only [mul_nonneg (h.nn i _ ht) (sq_nonneg (w x t - b))]

theorem quadratic {u r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v)
    (h : ∀ a : ℝ, 2*a*u - a^2*r ≤ v) : u^2 ≤ v*r := by
  rcases hr.eq_or_lt with he|he
  · by_cases h0 : u = 0
    · rw [←he,h0];norm_num
    have hh := h ((v+1)/u)
    rw [←he,mul_zero,sub_zero, mul_assoc,div_mul_cancel₀ _ h0] at hh
    linarith
  · have hh := h (u/r)
    field_simp at hh
    linarith

theorem Signal.graph {H T : ι → ℝ} {C : ι → ι → ℝ} {k : ℝ}
    (s : Signal p Y x) (ha : Split p a) (h : Graph (fun i => R (a i)) H T C k) :
    0 ≤ (∑ i, H i * V (a i) x) +
      charge C (fun i => R (a i)) (fun i => U (a i) x) (fun i => V (a i) x) := by
  have hw := w_cont s.cx
  apply h.bound _ _ (fun i => ha.V_nn i x)
  · intro i
    apply quadratic (unit.mass_nn (ha.nn i)) (ha.V_nn i x) (ha.variance i s.cx)
  · change (∑ i, prodI (a i) (w x))^2 ≤ eps * (∑ i, R (a i)) * ∑ i, prodI (a i) (fun t => w x t ^ 2)
    rw [ha.total_prod hw,ha.total_mass,ha.total_prod (hw.pow 2),mul_right_comm]
    apply quadratic (unit.mass_nn fun _ ht => rho_nn s.pos ht)
      (mul_nonneg (show 0 ≤ eps by unfold eps;norm_num)
        (unit.mass_nn fun _ ht => mul_nonneg (rho_nn s.pos ht) (sq_nonneg _))) s.weighted

end Impact.Gap
