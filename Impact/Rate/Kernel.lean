import Impact.Rate.Bump
/-! The integral of the second difference over a band of shifts.
There is no exclusion when the translation hits the diagonal within the band. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def gapK (h x : ℝ) := 2*evenK x-evenK (x+h)-evenK (x-h)

variable {a b x h : ℝ}

theorem exp_cont (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn exponent (uIcc a b) := by
  rw [uIcc_of_le hab]
  exact continuousOn_id.rpow_const (fun t ht => Or.inl (ha.trans_le ht.1).ne')

theorem gap_even (h x : ℝ) : gapK h (-x) = gapK h x := by
  rw [gapK,gapK,even_inv,show -x+h=-(x-h) by ring,
    show -x-h=-(x+h) by ring,even_inv,even_inv]
  ring

theorem gap_meas : Measurable (Function.uncurry gapK) := by
  have := evenMeas
  unfold Function.uncurry gapK
  fun_prop

theorem gap_pos_band (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) :
    (∫ h in Ioc a b, exponent h * gapK h x) = bumpAt a x - bumpAt b x := by
  have hb := ha.trans_le hab
  have h0 : IntegrableOn (fun h => exponent h*evenK x) (Ioc a b) :=
    ((intervalIntegrable_const (c:=evenK x)).continuousOn_mul (exp_cont ha hab)).1
  have hp : IntervalIntegrable (fun h => evenK (x+h)) volume a b := by
    simpa only [add_sub_cancel_left] using (even_ii (x+a) (x+b)).comp_add_left x
  have hm : IntervalIntegrable (fun h => evenK (x-h)) volume a b := by
    simpa only [sub_sub_cancel] using (even_ii (x-a) (x-b)).comp_sub_left x
  have hp' := (hp.continuousOn_mul (exp_cont ha hab)).1
  have hm' := (hm.continuousOn_mul (exp_cont ha hab)).1
  have r0 := reciprocal ha hab hx 0
  have rp := reciprocal ha hab hx 1
  have rm := reciprocal ha hab hx (-1)
  simp only [mul_zero,add_zero] at r0
  simp only [mul_one] at rp
  simp only [mul_neg_one,←sub_eq_add_neg] at rm
  simp only [gapK,mul_sub,show ∀ h, exponent h*(2*evenK x)=2*(exponent h*evenK x)
    from fun h => by ring]
  have h1 : IntegrableOn (fun h => 2*(exponent h*evenK x)-exponent h*evenK (x+h)) (Ioc a b) :=
    (h0.const_mul 2).sub hp'
  rw [integral_sub h1 hm',integral_sub (h0.const_mul 2) hp',
    integral_const_mul,r0,rp,rm,bumpAt,bumpAt,abs_of_pos hx,bump,bump]
  field_simp
  ring

theorem gap_band (ha : 0 < a) (hab : a ≤ b) (hx : x ≠ 0) :
    (∫ h in Ioc a b, exponent h * gapK h x) = bumpAt a x - bumpAt b x := by
  rcases hx.lt_or_gt with hn|hp
  · simpa only [gap_even,bumpAt,abs_neg] using gap_pos_band ha hab (neg_pos.mpr hn)
  exact gap_pos_band ha hab hp

end Impact.Rate

