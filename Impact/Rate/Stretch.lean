import Impact.Rate.Budget
import Impact.Choice.Ordinary
/-! Compress an extended trading horizon back to one. A different
translation of each factor changes only the argument of the kernel. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def liftAt (h s : ℝ) (f : ℝ → ℝ) (t : ℝ) := f ((1+h)*t-s)
def pay (h : ℝ) := (1+h)^(3/4:ℝ)
def factor (h : ℝ) := (1+h)*pay h
def ret (s : ℝ) (p : ℝ × ℝ) := G (p.1-p.2+s)
def flow (s : ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) := ret s p * (f p.1*g p.2)
def skew (s : ℝ) (f g : ℝ → ℝ) := ∫ p, flow s f g p ∂pairs

variable {h s r : ℝ} {f g : ℝ → ℝ}

theorem lift_held (hf : Held f) (hs : 0 ≤ s) (hs' : s ≤ h) :
    Held (liftAt h s f) := by
  obtain ⟨C,hf'⟩ := hf.nice
  have hh := hs.trans hs'
  refine ⟨⟨C,hf'.meas.comp (show Measurable (fun t : ℝ => (1+h)*t-s) by fun_prop),
    fun _ => hf'.bound _⟩,?_⟩
  intro t ht
  apply hf.off
  rintro ⟨ht1,ht2⟩
  have hd : 0 < 1+h := by positivity
  apply ht
  change 0 < (1+h)*t-s at ht1
  change (1+h)*t-s ≤ 1 at ht2
  exact ⟨pos_of_mul_pos_right (by linarith : 0 < (1+h)*t) hd.le,
    le_of_mul_le_mul_left (by linarith : (1+h)*t ≤ (1+h)*1) hd⟩

theorem scaled_mass (hf : ∀ t ∉ unit.dom, f t=0) (hs : 0 ≤ s) (hs' : s ≤ h) :
    (1+h) * (∫ t, liftAt h s f t ∂μ) = ∫ t, f t ∂μ := by
  have hh := hs.trans hs'
  have hd : 0 < 1+h := by positivity
  have he : ∀ t ∉ unit.dom, liftAt h s f t=0 := by
    intro t ht
    apply hf
    intro ht'
    change 0 < (1+h)*t-s ∧ (1+h)*t-s ≤ 1 at ht'
    exact ht ⟨pos_of_mul_pos_right (by linarith : 0 < (1+h)*t) hd.le,
      le_of_mul_le_mul_left (by linarith : (1+h)*t ≤ (1+h)*1) hd⟩
  rw [μ,setIntegral_eq_integral_of_forall_compl_eq_zero he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  unfold liftAt
  rw [Measure.integral_comp_mul_left (fun t => f (t-s)),integral_sub_right_eq_self,
    smul_eq_mul,abs_of_pos (inv_pos.mpr hd),mul_inv_cancel_left₀ hd.ne']

theorem flow_ig (hf : Nice f) (hg : Nice g) (s : ℝ) :
    Integrable (flow s f g) pairs := by
  have hm : Measurable (ret s) :=
    G_meas.comp ((measurable_fst.sub measurable_snd).add measurable_const)
  have hi : Integrable (ret s) pairs := by
    apply (sl_ig s).mono' hm.aestronglyMeasurable
    filter_upwards with p
    rw [ret,Real.norm_eq_abs,abs_of_nonneg (G_nn _),sl,evenK]
    exact le_add_of_nonneg_right (G_nn _)
  exact hf.choose_spec.ig_rect hg.choose_spec _ _ hi

theorem skew_zero (f g : ℝ → ℝ) : skew 0 f g = form unit unit f g := by
  simp only [skew,flow,ret,add_zero,form,integrand,kern]

theorem pay_pos (hh : 0 ≤ h) : 0 < pay h := Real.rpow_pos_of_pos (by linarith) _
theorem factor_pos (hh : 0 ≤ h) : 0 < factor h :=
  mul_pos (by positivity) (pay_pos hh)

theorem pay_cancel (hh : 0 ≤ h) :
    (1+h)*(1+h)*(1+h)^(-1/4:ℝ) = factor h := by
  have hd : 0 < 1+h := by positivity
  rw [mul_assoc,mul_comm (1+h) ((1+h)^(-1/4:ℝ)),←Real.rpow_add_one hd.ne',
    show (-1/4:ℝ)+1=3/4 by norm_num]
  rfl

theorem scaled_form (hf : Held f) (hg : Held g)
    (hs : 0 ≤ s) (hs' : s ≤ h) (hr : 0 ≤ r) (hr' : r ≤ h) :
    factor h * form unit unit (liftAt h s f) (liftAt h r g) = skew (s-r) f g := by
  have hh := hs.trans hs'
  have hd : 0 < 1+h := by positivity
  have h1 := (lift_held hf hs hs').nice
  have h2 := (lift_held hg hr hr').nice
  rw [form,integral_prod _ (h1.form_ig h2),skew,integral_prod _ (flow_ig hf.nice hg.nice _)]
  have h3 : ∀ t ∉ unit.dom, (∫ u, flow (s-r) f g (t,u) ∂μ)=0 := by
    intro t ht
    simp only [flow,hf.off t ht,zero_mul,mul_zero,integral_zero]
  rw [←scaled_mass h3 hs hs',←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  let X := (1+h)*t-s
  change factor h * _ = (1+h)*(∫ u, flow (s-r) f g (X,u) ∂μ)
  have h4 : ∀ u ∉ unit.dom, flow (s-r) f g (X,u) = 0 := by
    intro u hu; simp only [flow,hg.off u hu,mul_zero]
  rw [←scaled_mass h4 hr hr',←integral_const_mul,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [flow,integrand,kern,ret,liftAt,X]
  rw [show (1+h)*t-s-((1+h)*u-r)+(s-r)=(1+h)*(t-u) by ring,K_scaled hd,
    ←pay_cancel hh]
  ring

theorem same_form (hf : Held f) (hg : Held g) (hs : 0 ≤ s) (hs' : s ≤ h) :
    factor h * form unit unit (liftAt h s f) (liftAt h s g) = form unit unit f g := by
  rw [scaled_form hf hg hs hs' hs hs',sub_self,skew_zero]

end Impact.Rate

