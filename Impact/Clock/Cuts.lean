import Impact.Clock.Balance
/-! Varying the location of a cut. A secant of the proportion can
see the kernel singularity only near the cut. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice
open Moving

variable {t u c d h : ℝ}

def split (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 < c ∧ c < p.1 then (p.1-p.2)⁻¹ else 0

theorem portion_early (ht : c ≤ u) (hu : u < t) : portion c (t,u) = 0 := by
  simp [portion,hu,min_eq_right (ht.trans hu.le),min_eq_right ht]

theorem portion_late (ht : t ≤ c) (hu : u < t) : portion c (t,u) = 1 := by
  simp [portion,hu,min_eq_left ht,min_eq_left (hu.le.trans ht),(sub_pos.mpr hu).ne']

theorem portion_mid (h : u ≤ c) (h' : c ≤ t) (hu : u < t) :
    portion c (t,u) = (c-u)/(t-u) := by
  simp [portion,hu,min_eq_right h',min_eq_left h]

theorem rise (hu : u < t) (h : c ≤ d) :
    |portion d (t,u) - portion c (t,u)| *(t-u) ≤ d-c := by
  have hh (x : ℝ) : portion x (t,u) * (t-u) = min t x - min u x := by
    simp [portion,hu,(sub_pos.mpr hu).ne']
  rw [←abs_of_pos (sub_pos.mpr hu),←abs_mul,sub_mul,hh,hh]
  have he (a : ℝ) : min a c ≤ min a d ∧ min a d ≤ min a c + (d-c) := by
    refine ⟨min_le_min le_rfl h,?_⟩
    rcases le_total a c with ha|ha
    · rw [min_eq_left ha];linarith [min_le_left a d]
    · rw [min_eq_right ha];linarith [min_le_right a d]
  rw [abs_le]
  constructor <;> linarith [(he t).1,(he t).2,(he u).1,(he u).2]

theorem direction (ht : t ≠ c) (hu : u ≠ c) :
    HasDerivAt (fun d => portion d (t,u)) (split c (t,u)) c := by
  by_cases h : u < t
  · rcases lt_or_gt_of_ne hu with hu|hu
    · rcases lt_or_gt_of_ne ht with ht|ht
      · simp only [split,not_lt.mpr ht.le,and_false,if_false]
        apply HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const c (1:ℝ))
        filter_upwards [lt_mem_nhds ht] with d hd using portion_late (le_of_lt hd) h
      · simp only [split,hu,ht,and_self,if_true]
        have hd : HasDerivAt (fun d => (d-u)/(t-u)) (t-u)⁻¹ c := by
          simpa using ((hasDerivAt_id' c).sub_const u).div_const (t-u)
        apply hd.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds hu,gt_mem_nhds ht] with d hd hd'
          using portion_mid (le_of_lt hd) (le_of_lt hd') h
    · simp only [split,not_lt.mpr hu.le,false_and,if_false]
      apply HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const c (0:ℝ))
      filter_upwards [gt_mem_nhds hu] with d hd using portion_early (le_of_lt hd) h
  · have hh : ¬(u < c ∧ c < t) := fun e => h (e.1.trans e.2)
    simp only [split,portion,h,hh,if_false]
    exact hasDerivAt_const _ _

theorem active (hu : u < t) (hn : portion (c+h) (t,u) ≠ portion c (t,u)) :
    |u-c| ≤ t-u+|h| := by
  rw [abs_le]
  constructor
  · by_contra! h1
    apply hn
    rw [portion_late (by linarith [neg_le_abs h]) hu,portion_late (by linarith [abs_nonneg h]) hu]
  · by_contra! h1
    apply hn
    rw [portion_early (by linarith [le_abs_self h]) hu,portion_early (by linarith [abs_nonneg h]) hu]

theorem factors {w x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (h1 : |w| *x ≤ a) (h2 : |w| ≤ 1) (h3 : y ≤ x+a) :
    |w| * Real.sqrt x * Real.sqrt y ≤ 2*a := by
  have h4 : |w| * y ≤ 2*a := by
    linarith only [mul_le_mul_of_nonneg_left h3 (abs_nonneg w),h1,
      mul_le_mul_of_nonneg_right h2 ha.le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]
  nlinarith only [mul_le_mul h1 h4 (mul_nonneg (abs_nonneg w) hy.le) ha.le, sq_nonneg a]

end Impact.Clock
