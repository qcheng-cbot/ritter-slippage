import Impact.Rate.Ordered
/-! A quantitative sector estimate for the ordered form. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {f g w : ℝ → ℝ} {r h k d : ℝ}

theorem twice (hf : Nice f) :
    Moving.energy f = 2*form unit unit f f := by
  have hi := hf.form_ig hf
  have he : (fun p : ℝ × ℝ => both p * (f p.1*f p.2)) =
      fun p => integrand f f p+integrand f f p.swap := by
    ext p
    simp only [both,integrand,Prod.fst_swap,Prod.snd_swap]
    ring
  have hj : Integrable (fun p => integrand f f p.swap) (rect unit unit) := hi.swap
  rw [Moving.energy,he]
  change ∫ p, integrand f f p + integrand f f p.swap ∂rect unit unit = _
  rw [integral_add hi hj,integral_prod_swap,form,two_mul]

theorem sector (hf : Held f) (hg : Held g) (a : ℝ) :
    0 ≤ a^2 * Moving.energy f + 2*a*coeff*form unit unit f g + Moving.energy g := by
  obtain ⟨hi,he⟩ := ordered_form hf hg
  let u (r : ℝ) := ∫ x, adjacent f g (r,x)
  have hu : Integrable u posReal := hi.integral_prod_left
  have hv : (∫ r, u r ∂posReal) = 16/5*coeff*form unit unit f g := by
    unfold u
    rw [←integral_prod _ hi,he]
  have h : 0 ≤ ∫ r, a^2*density f r+2*a*u r+density g r ∂posReal := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hi.prod_right_ae] with r hr hr'
    have hp : 0 < r := hr
    have hx := ((hf.box_ig hp.le).comp_add_right r).const_mul (weight r)
    have hy := (hg.box_ig hp.le).const_mul (weight r)
    have hx' : Integrable (fun x => a^2*(weight r*box f r (x+r)^2)+2*a*adjacent f g (r,x)) :=
      (hx.const_mul _).add (hr'.const_mul _)
    unfold density Moving.sq u
    rw [←integral_add_right_eq_self (fun x => box f r x ^ 2) r,
      ←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_const_mul,
      ←integral_add (hx.const_mul _) (hr'.const_mul _),←integral_add
        hx' hy]
    apply integral_nonneg
    intro x
    simp only [adjacent]
    convert mul_nonneg (Real.rpow_nonneg hp.le (-9/4:ℝ))
      (sq_nonneg (a*box f r (x+r)+box g r x)) using 1
    unfold weight
    ring
  have hu' : Integrable (fun r => a^2*density f r+2*a*u r) posReal :=
    (hf.transfer.1.const_mul _).add (hu.const_mul _)
  rw [integral_add hu' hg.transfer.1,
    integral_add (hf.transfer.1.const_mul _) (hu.const_mul _),integral_const_mul,
    integral_const_mul,hf.transfer.2,hg.transfer.2,hv] at h
  linarith only [h]

theorem mass_balance (hf : Nice f) (hg : Nice g)
    (he : ∀ t, w t = g t - k*f t) :
    form unit unit f w = form unit unit f g - k * form unit unit f f := by
  unfold form
  rw [←integral_const_mul,←integral_sub (hf.form_ig hg) ((hf.form_ig hf).const_mul _)]
  apply integral_congr_ae
  filter_upwards with p
  rw [integrand,he,integrand,integrand]
  ring

theorem coercive (hf : Held f) (hg : Held g) (hw : Held w)
    (he : ∀ t, w t = g t - k*f t) :
    (coeff*k/2)^2 * Moving.energy f ≤
      (coeff^2*k)*form unit unit f g + Moving.energy w := by
  have h := sector hf hw (coeff*k/2)
  rw [mass_balance hf.nice hg.nice he,twice hf.nice] at h
  rw [twice hf.nice]
  linarith only [h]

end Impact.Rate
