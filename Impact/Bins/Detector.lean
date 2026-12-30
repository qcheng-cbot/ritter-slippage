import Impact.Bins.Cluster
/-! Turn convergence of two moments into lower bounds on actual time
spent at specified speeds. Each sign must be tested separately. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

variable {x y a b e : ℝ}

def band (A e x : ℝ) := 0 < x ∧ |x-A| < e*A

def mark (A e x : ℝ) : ℝ := by
  classical
  exact if band A e x then 1 else 0

def toll (e : ℝ) := (e/4)^2

def phi (a x : ℝ) := spent (1/a) (Real.sqrt x) ((Real.sqrt x)^2)

theorem toll_pos (he : 0 < e) : 0 < toll e := by unfold toll;positivity

theorem toll_cap (he : 0 < e) (he' : e ≤ 1) : toll e ≤ 1 := by
  unfold toll
  nlinarith only [he,he']

theorem mark_nn (A e x) : 0 ≤ mark A e x := by unfold mark;split <;> norm_num
theorem mark_le (A e x) : mark A e x ≤ 1 := by unfold mark;split <;> norm_num

theorem mark_meas (A e) : Measurable (mark A e) := by
  have hm : MeasurableSet {x : ℝ | band A e x} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const)
  exact Measurable.ite hm measurable_const measurable_const

theorem phi_eq (a x) : phi a x = 1-(1-1/a*Real.sqrt x)^2 := by
  unfold phi spent
  ring

theorem phi_zero (a : ℝ) (hx : x ≤ 0) : phi a x = 0 := by
  simp [phi,spent,Real.sqrt_eq_zero_of_nonpos hx]

theorem phi_le (a x) : phi a x ≤ 1 := by rw [phi_eq];exact sub_le_self _ (sq_nonneg _)

theorem detected (ha : 0 < a) (he : 0 < e) (he' : e ≤ 1)
    (hh : 1-toll e < phi a x) : band (a^2) e x := by
  have hx : 0 < x := by
    by_contra! h
    rw [phi_zero _ h] at hh
    linarith only [hh,toll_cap he he']
  rw [phi_eq,toll] at hh
  have ht : |1-1/a*Real.sqrt x| < e/4 := by
    by_contra! h
    have hw := pow_le_pow_left₀ (show 0 ≤ e/4 by positivity) h 2
    rw [sq_abs] at hw
    linarith only [hh,hw]
  have hl : |a-Real.sqrt x| < e/4*a := by
    rw [←show (1-1/a*Real.sqrt x)*a=a-Real.sqrt x by field_simp,abs_mul,abs_of_pos ha]
    exact mul_lt_mul_of_pos_right ht ha
  have hz : a+Real.sqrt x ≤ 4*a := by
    linarith only [hl,neg_le_abs (a-Real.sqrt x),mul_le_mul_of_nonneg_right he' ha.le,ha]
  refine ⟨hx,?_⟩
  rw [abs_sub_comm,show a^2-x=(a-Real.sqrt x)*(a+Real.sqrt x) by
    rw [mul_comm,←sq_sub_sq,Real.sq_sqrt hx.le],abs_mul,abs_of_nonneg (show 0 ≤ a+Real.sqrt x by positivity)]
  calc
    _ < (e/4*a)*(4*a) := (mul_lt_mul_of_pos_right hl (show 0 < a+Real.sqrt x by positivity)).trans_le
      (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = _ := by ring

theorem scalar (ha : 0 < a) (he : 0 < e) (he' : e ≤ 1) (b x : ℝ) :
    phi a x+(1-toll e)*phi b (-x)-(1-toll e) ≤ toll e*mark (a^2) e x := by
  rcases le_total x 0 with hx|hx
  · rw [phi_zero _ hx]
    linarith only [mul_le_mul_of_nonneg_left (phi_le b (-x)) (sub_nonneg.mpr (toll_cap he he')),
      mul_nonneg (toll_pos he).le (mark_nn (a^2) e x)]
  rw [phi_zero b (neg_nonpos.mpr hx),mul_zero,add_zero]
  by_cases h : band (a^2) e x
  · unfold mark;rw [if_pos h];linarith only [phi_le a x]
  linarith only [le_of_not_gt (fun hu => h (detected ha he he' hu)),
    mul_nonneg (toll_pos he).le (mark_nn (a^2) e x)]

theorem move (ha : 0 < a) (h : Reduced x y) :
    phi a y - (1/a)^2*(|x|-|y|) ≤ phi a x := by
  rcases h with ⟨hy,h⟩|⟨h,hy⟩
  · have hx := hy.trans h
    unfold phi spent
    rw [Real.sq_sqrt hx,Real.sq_sqrt hy,abs_of_nonneg hx,abs_of_nonneg hy]
    linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (show 0 ≤ 1/a by positivity)]
  rw [phi_zero _ hy,phi_zero _ (h.trans hy)]
  exact sub_le_self _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Reduced.vol (Or.inr ⟨h,hy⟩))))

theorem lower (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (he' : e ≤ 1)
    (h : Reduced x y) :
    phi a y + (1-toll e)*phi b (-y) - (1-toll e) -
      ((1/a)^2+(1-toll e)*(1/b)^2) * (|x|-|y|) ≤ toll e*mark (a^2) e x := by
  have h1 := move ha h
  have h2 := move hb h.flip
  rw [abs_neg,abs_neg] at h2
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (toll_cap he he')),
    scalar ha he he' b x]

end Impact.Bins
