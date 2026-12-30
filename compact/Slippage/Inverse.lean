import Slippage.Exact

/- 35  Impact.Gap.Mean -/
section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def ell (t : ℝ) := t ^ (-3/4 : ℝ)

theorem ell_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ell t := Real.rpow_nonneg ht _

theorem ell_int : IntegrableOn ell unit.dom :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -3/4))

def prodI (f g : ℝ → ℝ) := unit.mass (fun t => f t * g t)

end Impact.Gap
end
end

/- 36  Impact.Gap.Beta -/
section
/-!
The degree 3/4 Abel integral has inverse normalization π√2.
The value is needed only through its positivity and a rational upper bound.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def B : ℝ := Real.pi * Real.sqrt 2
theorem B_pos : 0 < B := by unfold B; positivity

theorem B_le : B ≤ 4443/1000 := by
  have hh : Real.sqrt 2 ≤ (141422:ℝ)/100000 := by
    rw [Real.sqrt_le_iff];norm_num
  unfold B
  exact (mul_le_mul Real.pi_lt_d4.le hh (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)

theorem evalB :
    Complex.betaIntegral (3/4) (1/4) = (B:ℂ) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=3/4) (t:=1/4)
    (by norm_num) (by norm_num)
  rw [show (3:ℂ)/4+1/4=1 by norm_num,Complex.Gamma_one,one_mul,mul_comm] at h
  have he := Complex.Gamma_mul_Gamma_one_sub (1/4)
  rw [show (1:ℂ)-1/4=3/4 by norm_num] at he
  rw [← h,he]
  have eq : Real.pi / Real.sin (Real.pi*(1/4)) = B := by
    rw [show Real.pi*(1/4) = Real.pi/4 by ring,Real.sin_pi_div_four,B]
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← eq]
  push_cast
  rfl

theorem beta_scaled {r : ℝ} (hr : 0 < r) :
    (∫ x in (0:ℝ)..r, G x * ell (r-x)) = B := by
  have hh := Complex.betaIntegral_scaled (3/4) (1/4) hr
  rw [show (3:ℂ)/4+1/4-1=0 by norm_num,Complex.cpow_zero,one_mul, evalB] at hh
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,← hh]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr.le] at ht
  dsimp only [G,ell]
  rw [posPow_of_nonneg _ ht.1,Complex.ofReal_mul,Complex.ofReal_cpow ht.1,
    Complex.ofReal_cpow (sub_nonneg.mpr ht.2)]
  push_cast
  norm_num

theorem shifted {a t : ℝ} (h : a < t) :
    (∫ u in a..t, ell (t-u) * G (u-a)) = B := by
  have he := intervalIntegral.integral_comp_sub_right (a:=a) (b:=t)
    (fun x => G x * ell (t-a-x)) a
  rw [sub_self,beta_scaled (sub_pos.mpr h)] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [show t-a-(u-a)=t-u by ring,mul_comm]

theorem shifted_int {a t : ℝ} (h : a < t) :
    IntervalIntegrable (fun u => ell (t-u)*G (u-a)) volume a t := by
  by_contra he
  exact B_pos.ne' ((shifted h).symm.trans (intervalIntegral.integral_undef he))

end Impact.Gap
end
end

/- 37  Impact.Gap.Smooth -/
section
/-!
Regularized left and right fractional derivatives. The functions on the
negative half-line are extensions used to simplify integration over cells.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def slope (h x : ℝ) := (3/4:ℝ) * (h+max x 0) ^ (-7/4:ℝ)
def wt (h x : ℝ) := if 0 ≤ x then slope h x else 0
def D (h : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ell h * f t - unit.mass (fun u => wt h (t-u) * f u)
def E (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ell h * f u - unit.mass (fun t => wt h (t-u) * f t)
def flip (f : ℝ → ℝ) (u : ℝ) := f (1-u)

variable {h : ℝ}

theorem wt_nn (hh : 0 < h) (x : ℝ) : 0 ≤ wt h x := by
  unfold wt slope
  split <;> positivity

theorem wt_eq {x : ℝ} (hx : 0 ≤ x) :
    wt h x = (3/4:ℝ) * (h+x)^(-7/4:ℝ) := by rw [wt,if_pos hx,slope,max_eq_left hx]

theorem slope_cont (hh : 0 < h) : Continuous (slope h) := by
  apply continuous_const.mul
  apply (continuous_const.add (continuous_id.max continuous_const)).rpow_const
  intro x
  exact Or.inl (add_pos_of_pos_of_nonneg hh (le_max_right x 0)).ne'

theorem wt_intL (hh : 0 < h) (t : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun u => wt h (t-u) * f u) unit.dom := by
  have he : (fun u => wt h (t-u)*f u) = (Iic t).indicator (fun u => slope h (t-u)*f u) := by
    ext u
    simp [Set.indicator,wt,sub_nonneg,ite_mul]
  rw [he]
  exact (unit.intg (((slope_cont hh).comp (continuous_const.sub continuous_id)).mul hf)).indicator
    measurableSet_Iic

theorem D_eq (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    D h f t = ell h * f t - ∫ u in (0:ℝ)..t, slope h (t-u) * f u := by
  rw [D,Cell.mass_eq,show unit.a = 0 from rfl,show unit.b = 1 from rfl]
  have hi := wt_intL hh t hf
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
    (hi.mono_set (Ioc_subset_Ioc le_rfl ht'))
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht').2
    (hi.mono_set (Ioc_subset_Ioc ht le_rfl))
  have he : (∫ u in t..(1:ℝ), wt h (t-u)*f u) = 0 := by
    rw [intervalIntegral.integral_of_le ht']
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    rw [wt,if_neg (not_le.mpr (sub_neg.mpr hu.1)),zero_mul]
  rw [←intervalIntegral.integral_add_adjacent_intervals h1 h2,he,add_zero]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht] at hu
  dsimp only
  rw [wt,if_pos (sub_nonneg.mpr hu.2)]

theorem E_eq (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : E h f t = D h (flip f) (1-t) := by
  simp only [D,E,flip,sub_sub_cancel,Cell.mass_eq,show unit.a = 0 from rfl,
    show unit.b = 1 from rfl]
  have he := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1)
    (fun x => wt h (x-t) * f x) 1
  rw [sub_self,sub_zero] at he
  rw [←he]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [show 1-u-t=1-t-u by ring]

theorem deriv_ell (hh : 0 < h) {u t : ℝ} (hu : u ≤ t) :
    HasDerivAt (fun x => ell (h+(t-x))) (slope h (t-u)) u := by
  have ht := add_pos_of_pos_of_nonneg hh (sub_nonneg.mpr hu)
  have hv := (((hasDerivAt_id' u).const_sub t).const_add h).rpow_const
    (p:= -3/4) (Or.inl ht.ne')
  convert hv using 1
  dsimp only [slope]
  rw [max_eq_left (sub_nonneg.mpr hu),show -3/4-(1:ℝ)= -7/4 by norm_num]
  ring

theorem integration (hh : 0 < h) {a t : ℝ} (ha : a ≤ t)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : IntervalIntegrable g volume a t)
    (hd : ∀ u ∈ Ioo a t, HasDerivAt f (g u) u) :
    ell h * f t - (∫ u in a..t, slope h (t-u)*f u) =
      ell (h+(t-a))*f a + ∫ u in a..t, ell (h+(t-u))*g u := by
  have h1 : ContinuousOn (fun u => ell (h+(t-u))) (uIcc a t) := by
    rw [uIcc_of_le ha]
    exact fun u hu => (deriv_ell hh hu.2).continuousAt.continuousWithinAt
  have h2 : Continuous (fun u => slope h (t-u)) :=
    (slope_cont hh).comp (continuous_const.sub continuous_id)
  have hh' := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt h1
    hf.continuousOn (u':=fun u => slope h (t-u)) (v':=g)
    (by rw [min_eq_left ha,max_eq_right ha];exact fun _ hx => deriv_ell hh hx.2.le)
    (by rwa [min_eq_left ha,max_eq_right ha])
    (h2.intervalIntegrable a t) hg
  rw [hh',sub_self,add_zero]
  ring

end Impact.Gap
end
end

/- 38  Impact.Gap.Pair -/
section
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
end
end

/- 39  Impact.Gap.Weak -/
section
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
end
end

/- 40  Impact.Gap.Convergence -/
section
/-!
Uniform domination for the regularized integrals against nonnegative
derivatives. The right endpoint is a null set.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def Controlled (u : ℕ → ℝ) (x : ℝ) : Prop :=
  (∀ n, 0 ≤ u n ∧ u n ≤ x) ∧ Tendsto u atTop (𝓝 x)

theorem Weak.of_controlled {f g : ℝ → ℝ} (hf : Continuous f) (hg : IntegrableOn g unit.dom)
    (h : ∀ t ∈ unit.dom, Controlled (fun n => D (step n) f t) (g t)) : Weak f g :=
  weak_of_bounded hf hg (fun n _ ht => (h _ ht).1 n) (fun _ ht => (h _ ht).2)

theorem ell_control {x : ℝ} (hx : 0 < x) :
    Controlled (fun n => ell (step n+x)) (ell x) := by
  constructor
  · intro n
    exact ⟨ell_nn (add_nonneg (step_pos n).le hx.le),
      Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_left (step_pos n).le) (by norm_num)⟩
  · have he : Tendsto (fun n => step n+x) atTop (𝓝 x) := by
      simpa using step_lim.add_const x
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).tendsto.comp he

theorem ae_ne (t : ℝ) : ∀ᵐ u : ℝ ∂volume, u ≠ t := by
  simp [ae_iff]

theorem smooth_limit {a t : ℝ} (ha : a ≤ t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a t) (hn : ∀ u ∈ Icc a t, 0 ≤ g u)
    (hi : IntervalIntegrable (fun u => ell (t-u) * g u) volume a t) :
    Controlled (fun n => ∫ u in a..t, ell (step n+(t-u))*g u)
      (∫ u in a..t, ell (t-u)*g u) := by
  have h0 (n : ℕ) : IntervalIntegrable (fun u => ell (step n+(t-u))*g u) volume a t := by
    apply hg.continuousOn_mul
    rw [uIcc_of_le ha]
    exact fun u hu => (deriv_ell (step_pos n) hu.2).continuousAt.continuousWithinAt
  have hp (n : ℕ) (u : ℝ) (hu : u ∈ Icc a t) :
      0 ≤ ell (step n+(t-u))*g u :=
    mul_nonneg (ell_nn (add_nonneg (step_pos n).le (sub_nonneg.mpr hu.2))) (hn _ hu)
  have hle (n : ℕ) (u : ℝ) (hu : u ∈ Ioo a t) :
      ell (step n+(t-u))*g u ≤ ell (t-u)*g u :=
    mul_le_mul_of_nonneg_right ((ell_control (sub_pos.mpr hu.2)).1 n).2 (hn _ (Ioo_subset_Icc_self hu))
  constructor
  · exact fun n => ⟨intervalIntegral.integral_nonneg ha (hp n),
      intervalIntegral.integral_mono_on_of_le_Ioo ha (h0 n) hi (hle n)⟩
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F:=fun n u => ell (step n+(t-u))*g u) (f:=fun u => ell (t-u)*g u) _ ?_ ?_ hi ?_
    · exact Eventually.of_forall fun n => (intervalIntegrable_iff.mp (h0 n)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [ae_ne t] with u hut hu
      rw [uIoc_of_le ha] at hu
      rw [Real.norm_eq_abs,abs_of_nonneg (hp n u (Ioc_subset_Icc_self hu))]
      exact hle n _ ⟨hu.1,lt_of_le_of_ne hu.2 hut⟩
    · filter_upwards [ae_ne t] with u hut hu
      rw [uIoc_of_le ha] at hu
      exact (ell_control (sub_pos.mpr (lt_of_le_of_ne hu.2 hut))).2.mul_const _

theorem weak_one : Weak (fun _ => 1) ell := by
  apply Weak.of_controlled continuous_const ell_int
  intro t ht
  change t ∈ Ioc (0:ℝ) 1 at ht
  have he (n : ℕ) : D (step n) (fun _ => 1) t = ell (step n+t) := by
    rw [D_eq (step_pos n) ht.1.le ht.2 continuous_const,
      integration (step_pos n) ht.1.le continuous_const
        (g:=fun _ => 0) intervalIntegrable_const (fun u _ => hasDerivAt_const u _)]
    simp only [sub_zero,mul_one,mul_zero,intervalIntegral.integral_zero,add_zero]
  simp only [he]
  exact ell_control ht.1

end Impact.Gap
end
end

/- 41  Impact.Gap.Inverse -/
section
/-!
For any piecewise constant driving signal, the regularized inverse
converges weakly to B times that signal. The half-open interval convention
also handles partition points correctly in the pointwise calculation.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

theorem F_deriv {a t : ℝ} (ht : a < t) :
    HasDerivAt (fun u => F (u-a)) (G (t-a)) t := by
  have h0 := sub_pos.mpr ht
  have hd := ((((hasDerivAt_id' t).sub_const a).rpow_const (p:=3/4)
    (Or.inl h0.ne')).const_mul (4/3))
  rw [G,posPow_of_nonneg _ h0.le]
  convert hd.congr_of_eventuallyEq (f₁:=fun u => F (u-a)) ?_ using 1
  · dsimp only
    rw [show (3:ℝ)/4-1= -1/4 by norm_num]
    ring
  · filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [F,posPow_of_nonneg _ (sub_nonneg.mpr (le_of_lt hu))]

def jump (a t : ℝ) := if a < t then B else 0

theorem jump_int (a : ℝ) : IntegrableOn (jump a) unit.dom := by
  have he : jump a = (Ioi a).indicator (fun _ => B) := by ext;simp [jump,Set.indicator]
  rw [he]
  exact (unit.intg continuous_const).indicator measurableSet_Ioi

theorem weak_F {a : ℝ} (ha : 0 ≤ a) :
    Weak (fun t => F (t-a)) (jump a) := by
  apply Weak.of_controlled (by fun_prop) (jump_int a)
  intro t ht
  change t ∈ Ioc (0:ℝ) 1 at ht
  have he (n : ℕ) : D (step n) (fun u => F (u-a)) t =
      ell (step n)*F (t-a) - ∫ u in (0:ℝ)..t, slope (step n) (t-u)*F (u-a) :=
    D_eq (step_pos n) ht.1.le ht.2 (by fun_prop)
  have h0 (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
      (∫ u in (0:ℝ)..b, slope (step n) (t-u)*F (u-a)) = 0 := by
    rw [intervalIntegral.integral_of_le hb]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
      rw [F_zero (sub_nonpos.mpr (hu.2.trans hba)),mul_zero]
  simp only [he,jump]
  split
  next h =>
    have hi : IntervalIntegrable (fun u => G (u-a)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).2
        (G_intR (⟨a,t,h⟩ : Cell) a)
    have he' (n : ℕ) : ell (step n)*F (t-a) -
        (∫ u in (0:ℝ)..t, slope (step n) (t-u)*F (u-a)) =
        ∫ u in a..t, ell (step n+(t-u))*G (u-a) := by
      have hi' : Continuous (fun u => slope (step n) (t-u)*F (u-a)) :=
        ((slope_cont (step_pos n)).comp (continuous_const.sub continuous_id)).mul (by fun_prop)
      rw [←intervalIntegral.integral_add_adjacent_intervals (hi'.intervalIntegrable 0 a)
        (hi'.intervalIntegrable a t),h0 n ha le_rfl,zero_add]
      have hh := integration (step_pos n) h.le (f:=fun u => F (u-a))
        (by fun_prop) hi (fun _ hu => F_deriv hu.1)
      simpa only [sub_self,F_zero le_rfl,mul_zero,zero_add] using hh
    simp only [he']
    have hh := smooth_limit h.le hi (fun _ _ => G_nn _) (shifted_int h)
    rwa [shifted h] at hh
  next h =>
    simp only [F_zero (sub_nonpos.mpr (le_of_not_gt h)),h0 _ ht.1.le (le_of_not_gt h),
      mul_zero,sub_zero]
    exact ⟨fun _ => ⟨le_rfl,le_rfl⟩,tendsto_const_nhds⟩

variable {ι : Type} [Fintype ι]

def response (r : Grid ι) (z : ι → ℝ) (t : ℝ) :=
  ∑ i, z i * (F (t-(r.cell i).a)-F (t-(r.cell i).b))
def source (r : Grid ι) (z : ι → ℝ) (t : ℝ) :=
  ∑ i, z i * (jump (r.cell i).a t - jump (r.cell i).b t)

theorem inverse (r : Grid ι) (z : ι → ℝ) : Weak (response r z) (source r z) := by
  apply Weak.sum (x:=fun i t => z i * (F (t-(r.cell i).a)-F (t-(r.cell i).b)))
    (y:=fun i t => z i * (jump (r.cell i).a t - jump (r.cell i).b t))
  intro i
  exact ((weak_F (r.ends i).1).sub (weak_F ((r.ends i).1.trans (r.cell i).lt.le))).scale _

theorem source_eq (r : Grid ι) (z : ι → ℝ) (i : ι) {t : ℝ} (ht : t ∈ (r.cell i).dom) :
    source r z t = z i * B := by
  unfold source
  rw [Finset.sum_eq_single i]
  · rw [jump,jump,if_pos ht.1,if_neg (not_lt_of_ge ht.2),sub_zero]
  · intro j _ hji
    have h : t ∉ (r.cell j).dom :=
      fun h => hji ((r.cover t (r.inside i ht)).unique h ht)
    rcases lt_or_ge (r.cell j).a t with h1|h1
    · have h2 : (r.cell j).b < t := lt_of_not_ge fun h2 => h ⟨h1,h2⟩
      rw [jump,jump,if_pos h1,if_pos h2,sub_self,mul_zero]
    · rw [jump,jump,if_neg (not_lt_of_ge h1),if_neg (not_lt_of_ge (h1.trans (r.cell j).lt.le)),
        sub_self,mul_zero]
  · simp

end Impact.Gap
end
end

/- 42  Impact.Gap.Monomial -/
section
/-!
Exact formulas for the regularized derivative of a polynomial in
the limit. A real recurrence avoids evaluating further beta integrals.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def coeff : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k:ℝ)+1)/(k+1/4)*coeff k

def betaMoment (t : ℝ) (k : ℕ) := ∫ u in (0:ℝ)..t, ell (t-u) * u^k

theorem ell_ref (t : ℝ) : IntervalIntegrable (fun u => ell (t-u)) volume 0 t := by
  have hi : IntervalIntegrable ell volume t 0 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa using hi.comp_sub_left t

theorem moment_int (t : ℝ) (k : ℕ) :
    IntervalIntegrable (fun u => ell (t-u)*u^k) volume 0 t :=
  (ell_ref t).mul_continuousOn (by fun_prop)

theorem moment_rec {t : ℝ} (ht : 0 < t) (k : ℕ) :
    betaMoment t (k+1) = 4 * ((k:ℝ)+1) * (t * betaMoment t k - betaMoment t (k+1)) := by
  let f := fun u : ℝ => -4*(t-u)^(1/4:ℝ)
  have hf : ContinuousOn f (uIcc 0 t) := by
    unfold f
    exact (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr (by norm_num)))).continuousOn
  have hd : ∀ u ∈ Ioo (min 0 t) (max 0 t), HasDerivAt f (ell (t-u)) u := by
    rw [min_eq_left ht.le,max_eq_right ht.le]
    intro u hu
    have he := ((((hasDerivAt_id' u).const_sub t).rpow_const (p:=1/4)
      (Or.inl (sub_pos.mpr hu.2).ne')).const_mul (-4))
    convert he using 1
    dsimp only [ell]
    rw [show (1:ℝ)/4-1= -3/4 by norm_num]
    ring
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hf
    (v:=fun u => u^(k+1)) (v':=fun u => ((k:ℝ)+1)*u^k) (by fun_prop)
    hd (by intro u _; simpa using hasDerivAt_pow (k+1) u) (ell_ref t)
    ((show Continuous (fun u : ℝ => ((k:ℝ)+1)*u^k) by fun_prop).intervalIntegrable _ _)
  have hz : f t = 0 := by simp [f,Real.zero_rpow]
  simp only [hz,zero_mul,zero_pow (show k+1 ≠ 0 by omega),mul_zero,sub_zero] at he
  unfold betaMoment
  rw [←intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((moment_int t k).const_mul _) (moment_int t (k+1)),
    ← intervalIntegral.integral_const_mul]
  refine (show _ = - (∫ u in (0:ℝ)..t, f u * (((k:ℝ)+1)*u^k)) by linarith only [he]).trans ?_
  rw [←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.le] at hu
  have hr : (t-u)^(1/4:ℝ) = ell (t-u)*(t-u) := by
    rcases sub_nonneg.mpr hu.2 |>.eq_or_lt with h|h
    · rw [←h,Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0),mul_zero]
    · rw [show (1:ℝ)/4 = -3/4+1 by norm_num,Real.rpow_add_one h.ne'];rfl
  dsimp only [f]
  rw [hr,pow_succ]
  ring

theorem moment_formula {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ((k:ℝ)+1) * betaMoment t k = ell t * (coeff (k+1)*t^(k+1)) := by
  induction k with
  | zero =>
    simp only [betaMoment,pow_zero,mul_one,ell]
    rw [intervalIntegral.integral_comp_sub_left (f:=fun u : ℝ => u^(-3/4:ℝ)),sub_self,sub_zero,
      integral_rpow (Or.inl (by norm_num)),Real.zero_rpow (by norm_num),
      Real.rpow_add_one ht.ne',coeff,coeff]
    push_cast
    ring
  | succ k ih =>
    have he := moment_rec ht k
    rw [coeff,pow_succ _ (k+1)]
    push_cast
    field_simp
    linear_combination he + 4*t*ih

theorem weak_monomial (k : ℕ) :
    Weak (fun t => t^k) (fun t => ell t * (coeff k * t^k)) := by
  cases k with
  | zero => simpa only [pow_zero,coeff,one_mul,mul_one] using weak_one
  | succ k =>
    apply Weak.of_controlled (by fun_prop) (Strict.mul_on _ ell_int (by fun_prop))
    intro t ht
    change t ∈ Ioc (0:ℝ) 1 at ht
    let g := fun u : ℝ => ((k:ℝ)+1)*u^k
    have hg : IntervalIntegrable g volume 0 t := (by unfold g;fun_prop : Continuous g).intervalIntegrable _ _
    have hh (n : ℕ) : D (step n) (fun t => t^(k+1)) t =
        ∫ u in (0:ℝ)..t, ell (step n+(t-u))*g u := by
      rw [D_eq (step_pos n) ht.1.le ht.2 (by fun_prop),
        integration (step_pos n) ht.1.le (f:=fun u => u^(k+1)) (by fun_prop) hg
          (fun u _ => by simpa [g] using hasDerivAt_pow (k+1) u),
        zero_pow (show k+1 ≠ 0 by omega),mul_zero,zero_add]
    have hi : IntervalIntegrable (fun u => ell (t-u)*g u) volume 0 t := by
      unfold g
      simp only [mul_left_comm (ell _) ((k:ℝ)+1)]
      exact (moment_int t k).const_mul _
    have hs := smooth_limit ht.1.le hg
      (fun u hu => mul_nonneg (by positivity) (pow_nonneg hu.1 _)) hi
    have eq : (∫ u in (0:ℝ)..t, ell (t-u)*g u) = ell t*(coeff (k+1)*t^(k+1)) := by
      unfold g
      simp only [mul_left_comm (ell _) ((k:ℝ)+1),intervalIntegral.integral_const_mul]
      exact moment_formula ht.1 k
    simp only [hh]
    rwa [eq] at hs

end Impact.Gap
end
end

