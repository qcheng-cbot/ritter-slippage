import Impact.Gap.Remainder
import Impact.Gap.Weight
import Impact.Adjoint
/-!
The cost of a round trip is invariant under a constant price shift.
Use this freedom to impose a weighted mean condition, then control a
different moment of the centered signal by a degree-eight inequality.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def ell (t : ℝ) := t ^ (-3/4 : ℝ)

theorem ell_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ell t := Real.rpow_nonneg ht _

theorem ell_int : IntegrableOn ell unit.dom :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -3/4))

def prodI (f g : ℝ → ℝ) := unit.mass (fun t => f t * g t)
def cent (Y : ℝ → ℝ) (t : ℝ) := amp t * phi (Y t)

@[fun_prop] theorem cent_cont {Y : ℝ → ℝ} (h : Continuous Y) : Continuous (cent Y) :=
  amp_cont.mul (phi_cont.comp h)

theorem center {v : ℝ → ℝ} (hv : Continuous v) :
    ∃ b : ℝ, prodI ell (cent (fun t => v t + b)) = 0 := by
  obtain ⟨M,hm,hM⟩ := Strict.bounded hv
  let f := fun b t => ell t * cent (fun u => v u + max (-M) (min b M)) t
  have hf (b : ℝ) : IntegrableOn (f b) unit.dom :=
    Strict.mul_on _ ell_int (cent_cont (hv.add continuous_const))
  have h : Continuous (fun b => unit.mass (f b)) := by
    apply continuous_of_dominated (F:=f) (bound:=fun t => ell t * amp t * (third (M+M))^5)
      (fun b => (hf b).aestronglyMeasurable) _ ((Strict.mul_on unit ell_int amp_cont).mul_const _)
    · exact ae_of_all _ fun t => by unfold f cent;fun_prop
    · intro b
      filter_upwards [ae_restrict_mem unit.meas] with t ht
      let a := max (-M) (min b M)
      have ha : |a| ≤ M := abs_le.mpr
        ⟨le_max_left _ _, max_le (by linarith) (min_le_right b M)⟩
      have h1 := (abs_add_le (v t) a).trans (add_le_add (hM t (unit.sub ht)) ha)
      change ‖ell t * (amp t * (third (v t+a))^5)‖ ≤ _
      rw [Real.norm_eq_abs,←mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg (ell_nn ht.1.le) (amp_nn t)),abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (third_bound h1) _) (mul_nonneg (ell_nn ht.1.le) (amp_nn t))
  have hL : unit.mass (f (-M)) ≤ 0 := by
    apply setIntegral_nonpos unit.meas
    intro t ht
    have hi := (abs_le.mp (hM t (unit.sub ht))).2
    dsimp only [f,cent]
    rw [min_eq_left (show -M ≤ M by linarith),max_self]
    exact mul_nonpos_of_nonneg_of_nonpos (ell_nn ht.1.le) (mul_nonpos_of_nonneg_of_nonpos (amp_nn t)
      ((by decide : Odd 5).pow_nonpos_iff.mpr (third_np (by linarith))))
  have hR : 0 ≤ unit.mass (f M) := by
    apply unit.mass_nn
    intro t ht
    have hi := (abs_le.mp (hM t (unit.sub ht))).1
    dsimp only [f,cent]
    rw [min_self,max_eq_right (show -M ≤ M by linarith)]
    exact mul_nonneg (ell_nn ht.1.le) (mul_nonneg (amp_nn t) (pow_nonneg (third_nn (by linarith)) _))
  obtain ⟨b,_,e⟩ := intermediate_value_Icc (show -M ≤ M by linarith) h.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨hL,hR⟩)
  exact ⟨max (-M) (min b M),e⟩

def rho (p : ℝ → ℝ) (t : ℝ) := ell t * (amp t * p t ^ 5)

theorem rho_int {p : ℝ → ℝ} (hp : Continuous p) : IntegrableOn (rho p) unit.dom :=
  Strict.mul_on _ ell_int (amp_cont.mul (hp.pow 5))

theorem rho_nn {p : ℝ → ℝ} (hp : ∀ t ∈ unit.closed, 0 < p t)
    {t : ℝ} (ht : t ∈ unit.dom) : 0 ≤ rho p t :=
  mul_nonneg (ell_nn ht.1.le) (mul_nonneg (amp_nn t) (pow_nonneg (hp _ (unit.sub ht)).le _))

structure Signal (p Y x : ℝ → ℝ) : Prop where
  cp : Continuous p
  pos : ∀ t ∈ unit.closed, 0 < p t
  cy : Continuous Y
  cx : Continuous x
  norm : ∀ t ∈ unit.closed, Y t = (p t * x t)^3
  zero : prodI ell (cent Y) = 0

theorem signal {p Y : ℝ → ℝ} (hp : Continuous p) (h : ∀ t ∈ unit.closed, 0 < p t)
    (hy : Continuous Y) (he : prodI ell (cent Y) = 0) : ∃ x, Signal p Y x := by
  let r := fun t : ℝ => max 0 (min 1 t)
  have hr : Continuous r := by unfold r;fun_prop
  have hh (t : ℝ) : 0 < p (r t) := h _ ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun t => third (Y t)/p (r t),hp,h,hy,
    (third_cont.comp hy).div (hp.comp hr) (fun t => (hh t).ne'),?_,he⟩
  intro t ht
  have ht' : r t = t := by unfold r;rw [min_eq_right (show t ≤ 1 from ht.2),max_eq_right (show 0 ≤ t from ht.1)]
  rw [ht',mul_div_cancel₀ _ (h t ht).ne',third_pow]

def w (x : ℝ → ℝ) (t : ℝ) := eta (x t)

@[fun_prop] theorem w_cont {x : ℝ → ℝ} (h : Continuous x) : Continuous (w x) := eta_cont.comp h

variable {p Y x : ℝ → ℝ}

theorem Signal.center_eq (h : Signal p Y x) (t : ℝ) (ht : t ∈ unit.closed) :
    cent Y t = amp t * (p t ^ 5 * x t ^ 5) := by
  rw [cent,phi,h.norm _ ht,pow_third,mul_pow]

theorem Signal.moment_eq (h : Signal p Y x) (t : ℝ) (ht : t ∈ unit.closed) :
    moment (Y t) = p t ^ 8 * (w x t)^2 := by
  rw [moment,h.norm _ ht,pow_third,mul_pow,w,eta_sq]

theorem Signal.weighted (h : Signal p Y x) (b : ℝ) :
    2*b*prodI (rho p) (w x) - b^2 * unit.mass (rho p)
      ≤ eps*prodI (rho p) (fun t => (w x t)^2) := by

  have hr := rho_int h.cp
  have ha := Strict.mul_on _ hr (w_cont h.cx)
  have hb := Strict.mul_on _ hr ((w_cont h.cx).pow 2)
  have hc := Strict.mul_on _ ell_int (cent_cont h.cy)
  have he := h.zero
  unfold prodI Cell.mass at he ⊢
  obtain ⟨a,rfl⟩ := eta_surj b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (ha.const_mul _) (hr.const_mul _)]
  refine le_trans ?_ (le_of_eq (show _ + gamma*a^3 * (∫ t in unit.dom, ell t * cent Y t)
    = _ from by rw [he,mul_zero,add_zero]))
  rw [← integral_const_mul (gamma*_),← integral_add (hb.const_mul _) (hc.const_mul _)]
  apply setIntegral_mono_on ((ha.const_mul _).sub (hr.const_mul _))
    ((hb.const_mul _).add (hc.const_mul _)) unit.meas
  intro t ht
  simp only [Pi.sub_apply,Pi.add_apply]
  have hh := mul_le_mul_of_nonneg_left (mean_point (x t) a) (rho_nn h.pos ht)
  rw [h.center_eq _ (unit.sub ht)]
  unfold w
  unfold rho at *
  linarith only [hh]

end Impact.Gap
