import Impact.Rate.Inversion
import Impact.Moving.Weighted
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! Uniform integrability in the sense of a common L¹ bound
for the two dilates obtained by reciprocal substitution. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {x h : ℝ}

theorem odd_primitive : Continuous oddF := F_cont.sub (F_cont.comp continuous_neg)
theorem bump_meas : Measurable bump := by have h := odd_primitive;unfold bump;fun_prop

theorem bump_near (hx : 0 < x) (hs : x ≤ 1/2) : |bump x| ≤ 5*G x := by
  have h := F_far hx (show x ≤ -(x-1) by linarith) (show -(x-1) ≤ x+1 by linarith)
  have hz : F x = 4/3*(G x*x) := by
    rw [F,posPow_of_nonneg _ hx.le]
    unfold G
    rw [posPow_of_nonneg _ hx.le,←Real.rpow_add_one hx.ne']
    norm_num
  have ho := F_mono (show -(x-1) ≤ x+1 by linarith)
  unfold bump oddF
  rw [F_zero (show -x ≤ 0 by linarith),F_zero (show -(x+1) ≤ 0 by linarith),
    F_zero (show x-1 ≤ 0 by linarith),abs_div,abs_of_pos hx,div_le_iff₀ hx,abs_le]
  constructor <;> nlinarith only [hz,h,ho,F_nn x]

theorem bump_far (hs : 2 ≤ x) :
    |bump x| ≤ 2*(2:ℝ)^(1/4:ℝ)*x^(-5/4:ℝ) := by
  have hx : 0 < x := by linarith
  have ht := F_far (show 0 < x/2 by linarith) (show x/2 ≤ x-1 by linarith)
    (show x-1 ≤ x+1 by linarith)
  rw [ordered_scale hx,show x+1-(x-1)=2 by ring] at ht
  have he : x^(-5/4:ℝ)*x=G x := by
    rw [←Real.rpow_add_one hx.ne',G,posPow_of_nonneg _ hx.le];norm_num
  unfold bump oddF
  rw [F_zero (show -x ≤ 0 by linarith),F_zero (show -(x+1) ≤ 0 by linarith),
    F_zero (show -(x-1) ≤ 0 by linarith),abs_div,abs_of_pos hx,div_le_iff₀ hx,
    mul_assoc (2*(2:ℝ)^(1/4:ℝ)),he,abs_le]
  constructor <;> linarith only [ht,F_mono (show x-1 ≤ x by linarith),
    F_mono (show x ≤ x+1 by linarith)]

theorem bump_int : IntegrableOn bump (Ioi 0) := by
  have h1 : IntegrableOn bump (Ioc 0 (1/2)) := by
    apply ((G_ii 0 (1/2)).1.const_mul 5).mono' bump_meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact bump_near hx.1 hx.2
  have h2 : IntegrableOn bump (Icc (1/2) 2) := by
    have hh := odd_primitive
    have hc : Continuous (fun x : ℝ => 2*oddF x - oddF (x+1) - oddF (x-1)) := by fun_prop
    exact ContinuousOn.integrableOn_Icc (hc.continuousOn.div continuousOn_id
      (by intro x hx; exact ne_of_gt (by linarith only [hx.1])))
  have h3 : IntegrableOn bump (Ioi 2) := by
    have hi : IntegrableOn (fun x : ℝ => x^(-5/4:ℝ)) (Ioi 2) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    apply (hi.const_mul (2*(2:ℝ)^(1/4:ℝ))).mono' bump_meas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact bump_far (le_of_lt hx)
  apply ((h1.union h2).union h3).mono_set
  intro t ht
  change 0 < t at ht
  rcases le_or_gt t (1/2) with h|h
  · exact Or.inl (Or.inl ⟨ht,h⟩)
  rcases le_or_gt t 2 with he|he
  · exact Or.inl (Or.inr ⟨h.le,he⟩)
  exact Or.inr he

theorem bump_full : Integrable (fun x => bump |x|) := by
  have hi := bump_int.integrable_indicator measurableSet_Ioi
  apply (hi.add hi.comp_neg).congr
  filter_upwards with x
  change (Ioi (0:ℝ)).indicator bump x + (Ioi (0:ℝ)).indicator bump (-x) = bump |x|
  rcases lt_trichotomy 0 x with hx|hx|hx
  · rw [abs_of_pos hx,indicator_of_mem (mem_Ioi.mpr hx),
      indicator_of_notMem (show -x ∉ Ioi (0:ℝ) by simp;linarith),add_zero]
  · subst x;simp [bump]
  · rw [abs_of_neg hx,indicator_of_notMem (mt mem_Ioi.mp (not_lt.mpr hx.le)),
      indicator_of_mem (mem_Ioi.mpr (neg_pos.mpr hx)),zero_add]

def total := ∫ x, |bump (|x|)|
theorem total_nonneg : 0 ≤ total := integral_nonneg fun _ => abs_nonneg _

theorem bumpAt_int (hh : 0 < h) :
    Integrable (bumpAt h) ∧ (∫ x, |bumpAt h x|) = total := by
  have he : bumpAt h = fun x => bump |x/h| / h := by
    ext x; rw [bumpAt,abs_div,abs_of_pos hh]
  rw [he]
  refine ⟨((integrable_comp_div_iff (fun x => bump |x|) hh.ne').mpr bump_full).div_const _,?_⟩
  simp only [abs_div (bump _) h,abs_of_pos hh]
  rw [integral_div,Measure.integral_comp_div (fun t => |bump (|t|)|),abs_of_pos hh,smul_eq_mul,
    mul_div_cancel_left₀ _ hh.ne']
  rfl

end Impact.Rate
