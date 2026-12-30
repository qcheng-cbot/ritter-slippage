import Impact.Clock.Split
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Uniform bounds for the difference quotients, including at small
time separations. The two factors come from rates and distance. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

def wt (p q a b e : ℝ) := modulate a e ^ p * modulate b e ^ q
def dw (p q a b e : ℝ) :=
  a*p*wt (p-1) q a b e + b*q*wt p (q-1) a b e

variable {a b e : ℝ}

theorem dw_good (p q : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (he : |e| < 1/2) :
    HasDerivAt (wt p q a b) (dw p q a b e) e := by
  have h (x : ℝ) : HasDerivAt (modulate x) x e := by
    simpa only [one_mul] using ((hasDerivAt_id' e).mul_const x).const_add (1:ℝ)
  have hh := ((h a).rpow_const (p:=p) (.inl (mod_pos ha he).ne')).mul
    ((h b).rpow_const (p:=q) (.inl (mod_pos hb he).ne'))
  unfold dw wt
  convert hh using 1
  ring

theorem wt_bound (p q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b e : ℝ, |a| ≤ 1 → |b| ≤ 1 → |e| < 1/2 → ‖wt p q a b e‖ ≤ C := by
  have bound (r : ℝ) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (1/2:ℝ) 2, ‖x^r‖ ≤ B := by
    have hc : ContinuousOn (fun x : ℝ => x^r) (Icc (1/2:ℝ) 2) :=
      continuousOn_id.rpow_const (fun x hx => .inl (ne_of_gt (by change 0 < x;linarith [hx.1])))
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨B,(norm_nonneg _).trans (hB 1 (by norm_num)),hB⟩
  obtain ⟨P,hp,hP⟩ := bound p
  obtain ⟨Q,hq,hQ⟩ := bound q
  refine ⟨P*Q,mul_nonneg hp hq,fun a b e ha hb he => ?_⟩
  have ha' := mod_bound ha he
  have hb' := mod_bound hb he
  rw [wt,norm_mul]
  exact mul_le_mul (hP _ ⟨ha'.1.le,ha'.2.le⟩) (hQ _ ⟨hb'.1.le,hb'.2.le⟩) (norm_nonneg _) hp

theorem dw_bound (p q : ℝ) :
    ∃ C : ℝ, ∀ a b e : ℝ, |a| ≤ 1 → |b| ≤ 1 → |e| < 1/2 → ‖dw p q a b e‖ ≤ C := by
  obtain ⟨P,hp,hP⟩ := wt_bound (p-1) q
  obtain ⟨Q,hq,hQ⟩ := wt_bound p (q-1)
  refine ⟨1*‖p‖*P+1*‖q‖*Q,fun a b e ha hb he => ?_⟩
  rw [dw]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.norm_eq_abs a ▸ ha) (norm_nonneg _))
      (hP _ _ _ ha hb he) (norm_nonneg _) (by positivity)
  · rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Real.norm_eq_abs b ▸ hb) (norm_nonneg _))
      (hQ _ _ _ ha hb he) (norm_nonneg _) (by positivity)

variable {α : Type} [MeasurableSpace α] {ν : Measure α} {f g v : α → ℝ}

theorem wt_meas (p q e : ℝ) (hg : Measurable g) (hv : Measurable v) :
    Measurable (fun x => wt p q (g x) (v x) e) :=
  ((measurable_const.add (measurable_const.mul hg)).pow_const p).mul
    ((measurable_const.add (measurable_const.mul hv)).pow_const q)

def stretch (p q : ℝ) (g v f : α → ℝ) (e : ℝ) (x : α) :=
  wt p q (g x) (v x) e * f x

theorem wt_ig (p q : ℝ) (hf : Integrable f ν) (hg : Measurable g) (hv : Measurable v)
    (bg : ∀ x, |g x| ≤ 1) (bv : ∀ x, |v x| ≤ 1) (he : |e| < 1/2) :
    Integrable (stretch p q g v f e) ν := by
  obtain ⟨C,_,hC⟩ := wt_bound p q
  exact hf.bdd_mul (wt_meas p q e hg hv).aestronglyMeasurable ⟨C,fun x => hC _ _ _ (bg x) (bv x) he⟩

theorem integrated (p q : ℝ) (hf : Integrable f ν) (hg : Measurable g) (hv : Measurable v)
    (bg : ∀ x, |g x| ≤ 1) (bv : ∀ x, |v x| ≤ 1) :
    HasDerivAt (fun e => ∫ x, stretch p q g v f e x ∂ν)
      (∫ x, (g x*p+v x*q)*f x ∂ν) 0 := by
  obtain ⟨C,hC⟩ := dw_bound p q
  have he0 : ∀ e ∈ Metric.ball (0:ℝ) (1/2), |e| < 1/2 := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using
      (show ∀ e : ℝ, |e| < 1/2 → |e| < 1/2 from fun _ h => h)
  let d := fun e x => dw p q (g x) (v x) e * f x
  have de : d 0 = fun x => (g x*p+v x*q)*f x := by
    ext; simp [d,dw,wt,modulate]
  rw [← de]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=ν) (F:=stretch p q g v f) (F':=d) (x₀:=0) (by norm_num : (0:ℝ)<1/2) ?_
    (wt_ig _ _ hf hg hv bg bv (by norm_num)) ?_ ?_ (hf.norm.const_mul C) ?_).2
  · exact Eventually.of_forall (fun e =>
      (wt_meas p q e hg hv).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · rw [de]
    exact ((hg.mul_const p).add (hv.mul_const q)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards with x e he
    simp only [d,norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ _ _ (bg x) (bv x) (he0 e he)) (norm_nonneg _)
  · filter_upwards with x e he
    exact (dw_good p q (bg x) (bv x) (he0 e he)).mul_const _

end Impact.Clock
