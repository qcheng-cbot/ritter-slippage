import Impact.Gap.Beta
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
