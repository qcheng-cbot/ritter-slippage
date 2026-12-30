import Impact.Rate.Cancel
/-! Integrating the linear cost error on a compact band. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {a b h e K : ℝ}

def price (e K h : ℝ) := exponent h * (e+K*h)

theorem budget (ha : 0 < a) (hab : a ≤ b) (he : 0 ≤ e) (hK : 0 ≤ K) :
    Integrable (price e K) (band a b) ∧
      (∫ h, price e K h ∂band a b) ≤ 4*e*a^(-3/4:ℝ) + 4*K*b^(1/4:ℝ) := by
  have hc := exp_cont ha hab
  have hb := ha.trans_le hab
  have hp : ContinuousOn (fun t : ℝ => t^(-3/4:ℝ)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.rpow_const (fun t ht => Or.inl (ha.trans_le ht.1).ne')
  have hn : 0 ∉ uIcc a b := by rw [uIcc_of_le hab];exact fun hh => not_le.mpr ha hh.1
  have h1 := hc.intervalIntegrable (μ:=volume)
  have h2 := hp.intervalIntegrable (μ:=volume)
  have eq : price e K =ᵐ[band a b] (fun t => e * exponent t + K * t^(-3/4:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hh := ha.trans ht.1
    unfold price exponent
    rw [mul_add,mul_comm _ e,mul_left_comm _ K,←Real.rpow_add_one hh.ne',
      show (-7/4:ℝ)+1= -3/4 by norm_num]
  refine ⟨((h1.const_mul e).add (h2.const_mul K)).1.congr eq.symm,?_⟩
  rw [integral_congr_ae eq,band,←intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  unfold exponent
  rw [integral_rpow (Or.inr ⟨by norm_num,hn⟩),integral_rpow (Or.inl (by norm_num)),
    show (-7/4:ℝ)+1= -3/4 by norm_num, show (-3/4:ℝ)+1=1/4 by norm_num]
  linarith only [mul_nonneg he (Real.rpow_nonneg ha.le (-3/4)),
    mul_nonneg he (Real.rpow_nonneg hb.le (-3/4)),
    mul_nonneg hK (Real.rpow_nonneg ha.le (1/4))]

variable {f g w : ℝ → ℝ} {k L U : ℝ}

theorem probe (hf : Held f) (hw : Held w) (ha : 0 < a) (hab : a ≤ b)
    (hk : 0 < k) (he : 0 ≤ e) (hK : 0 ≤ K)
    (hwg : ∀ t, w t = g t - k*f t)
    (hd : ∀ h ∈ Ioc a b, Held (diff f h) ∧ Held (diff g h) ∧ Held (diff w h) ∧
      form unit unit (diff f h) (diff g h) ≤ e+K*h)
    (hL : 0 ≤ L) (hl : ∀ h ∈ Icc a (2*a), L ≤ Moving.sq (avg f h))
    (hU : 0 ≤ U) (hu : ∀ h ∈ Icc b (2*b), Moving.sq (avg f h) ≤ U) :
    (coeff*k/2)^2 * (4*(L/2-U)) ≤ 13*((coeff^2*k)*(4*e*a^(-3/4:ℝ)+4*K*b^(1/4:ℝ))
      + 2*total*Moving.sq w) := by
  have hf' := fun h hh => (hd h hh).1
  have hw' := fun h hh => (hd h hh).2.2.1
  obtain ⟨hi,hi'⟩ := budget ha hab he hK
  obtain ⟨hj,hj'⟩ := square_estimate hw ha hab hw'
  have hh := (combine hf ha hab hf').1
  have hh' : (coeff*k/2)^2 * (∫ h, densityE f h ∂band a b) ≤
      (coeff^2*k) * (∫ h, price e K h ∂band a b) + (∫ h, densityE w h ∂band a b) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_add (hi.const_mul _) hj]
    apply integral_mono_ae (hh.const_mul _) ((hi.const_mul _).add hj)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hmem
    obtain ⟨hdf,hdg,hdw,hb⟩ := hd h hmem
    have hm := (coercive (k:=k) hdf hdg hdw (fun t => by
      unfold diff;rw [hwg,hwg];ring)).trans (add_le_add
        (mul_le_mul_of_nonneg_left hb (show 0 ≤ coeff^2*k by positivity)) le_rfl)
    have hx : 0 ≤ exponent h := Real.rpow_nonneg (ha.trans hmem.1).le _
    simp only [Pi.add_apply,densityE,price]
    linarith only [mul_le_mul_of_nonneg_left hm hx]
  have hv := hh'.trans (add_le_add (mul_le_mul_of_nonneg_left hi' (by positivity)) hj')
  linarith only [hv,mul_le_mul_of_nonneg_left (exit_band hf ha hab hf' hL hl hU hu)
    (sq_nonneg (coeff*k/2))]

end Impact.Rate

