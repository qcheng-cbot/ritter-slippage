import Impact.Whole.Weight
/-! A quadratic energy estimate. The two one-sided derivatives of
the weight enter through the same nonnegative square. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Gap

variable {f g : ℝ → ℝ} {t u h : ℝ}

def aux (f : ℝ → ℝ) (t : ℝ) := f t ^ 2 / max (profile t) 1

@[fun_prop] theorem continuous_aux (hf : Continuous f) : Continuous (aux f) := by
  unfold aux
  exact (hf.pow 2).div (wprofile.cf.max continuous_const)
    fun _ => (zero_lt_one.trans_le (le_max_right _ _)).ne'

theorem aux_eq (f : ℝ → ℝ) (ht : t ∈ unit.closed) :
    aux f t * profile t = f t*f t := by
  have hp : (1:ℝ) ≤ profile t := by
    change t ∈ Icc (0:ℝ) 1 at ht
    unfold profile;linarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  rw [aux,max_eq_left hp,div_mul_cancel₀ _ (profile_pos ht).ne',sq]

theorem cross (f : ℝ → ℝ) (ht : t ∈ unit.closed) (hu : u ∈ unit.closed) :
    f t*f u + f t*f u ≤ aux f t*profile u + profile t*aux f u := by
  apply le_of_mul_le_mul_right _ (mul_pos (profile_pos ht) (profile_pos hu))
  have hs := sq_nonneg (f t*profile u-profile t*f u)
  linarith only [hs,congrArg (fun x => x*profile u^2) (aux_eq f ht),
    congrArg (fun y => profile t^2*y) (aux_eq f hu)]

theorem raw (hf : Continuous f) (hh : 0 < h) :
    prodI (D h profile) (aux f) + prodI (E h profile) (aux f) ≤
      prodI (D h f) f + prodI (D h f) f := by
  have ha := continuous_aux hf
  have hp := wprofile.cf
  rw [←diag_L hh ha hp,←diag_R hh hp ha,←diag_L hh hf hf]
  have hd : prodI (aux f) profile = prodI f f :=
    unit.mass_congr fun _ ht => aux_eq _ (unit.sub ht)
  have he : prodI profile (aux f) = prodI f f := (prod_comm _ _).trans hd
  let k (a b : ℝ → ℝ) (r : ℝ × ℝ) := a r.1*b r.2
  have hs : area unit unit h (k f f) + area unit unit h (k f f) ≤
      area unit unit h (k (aux f) profile) + area unit unit h (k profile (aux f)) := by
    have hi (a b : ℝ → ℝ) (hu : Continuous a) (hv : Continuous b) :=
      area_int unit unit hh (A:=k a b) (by unfold k;fun_prop)
    unfold area
    rw [←integral_add (hi f f hf hf) (hi f f hf hf),
      ←integral_add (hi _ _ ha hp) (hi _ _ hp ha)]
    apply integral_mono_ae ((hi _ _ hf hf).add (hi _ _ hf hf))
      ((hi _ _ ha hp).add (hi _ _ hp ha))
    unfold rect
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (unit.meas.prod unit.meas)] with r hr
    dsimp only [Pi.add_apply,k]
    rw [←mul_add (wt h _),←mul_add (wt h _)]
    exact mul_le_mul_of_nonneg_left (cross _ (unit.sub hr.1) (unit.sub hr.2)) (wt_nn hh _)
  unfold diag
  rw [hd,he]
  unfold k at hs
  linarith only [hs]

theorem energy (hf : Weak f g) :
    B * prodI f f ≤ 2*prodI g f := by
  have ha := continuous_aux hf.cf
  have h := le_of_tendsto_of_tendsto' ((wprofile.lim ha).add (right_weak.right ha))
    ((hf.lim hf.cf).add (hf.lim hf.cf)) (fun n => raw hf.cf (step_pos n))
  rw [two_mul]
  refine le_trans ?_ h
  have hi := Strict.mul_on unit wprofile.ig ha
  have hj := Strict.mul_on unit (flip_int right_weak.ig) ha
  unfold prodI Cell.mass
  rw [←integral_const_mul,←integral_add hi hj]
  apply integral_mono_ae ((unit.intg (hf.cf.mul hf.cf)).const_mul _) (hi.add hj)
  filter_upwards [ae_restrict_mem unit.meas, ae_restrict_of_ae (ae_ne 1)] with t ht hn
  have hn0 : 0 ≤ aux f t := div_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_right _ _))
  rw [←aux_eq f (unit.sub ht)]
  have hv := mul_le_mul_of_nonneg_right (potential ht.1 (lt_of_le_of_ne ht.2 hn)) hn0
  dsimp only [Pi.add_apply]
  linarith only [hv]

end Impact.Whole

