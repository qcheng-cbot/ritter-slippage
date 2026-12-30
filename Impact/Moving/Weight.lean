import Impact.Choice.Ledger
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
/-! The quarter-power kernel is a positive weighted integral of triangular
kernels. Intervals with one common endpoint include at most a null set. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

abbrev posReal : Measure ℝ := volume.restrict (Ioi 0)
abbrev boxes : Measure (ℝ × ℝ) := posReal.prod volume

def weight (r : ℝ) := r^(-9/4:ℝ)
def tent (d r : ℝ) := max (r-d) 0

theorem weighted {d : ℝ} (hd : 0 < d) :
    Integrable (fun r => weight r * tent d r) posReal ∧
    (∫ r, weight r * tent d r ∂posReal) = (16/5)*G d := by
  let f := fun r : ℝ => r^(-5/4:ℝ)
  let k := fun r => f r - d*weight r
  have hi : IntegrableOn f (Ioi d) := integrableOn_Ioi_rpow_of_lt (by norm_num) hd
  have hj : IntegrableOn weight (Ioi d) := integrableOn_Ioi_rpow_of_lt (by norm_num) hd
  have hk : IntegrableOn k (Ioi d) := hi.sub (hj.const_mul _)
  have he : (fun r => weight r * tent d r) = (Ioi d).indicator k := by
    ext r
    by_cases hr : d < r
    · rw [indicator_of_mem (mem_Ioi.mpr hr)]
      have hp := hd.trans hr
      unfold k f weight
      rw [tent,max_eq_left (sub_nonneg.mpr hr.le),mul_sub,mul_comm _ d]
      congr 1
      rw [show (-5/4:ℝ)= -9/4+1 by norm_num,Real.rpow_add_one hp.ne']
    · rw [indicator_of_notMem (mt mem_Ioi.mp hr),tent,
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hr)),mul_zero]
  rw [he]
  have hs : Ioi d ⊆ Ioi 0 := Ioi_subset_Ioi hd.le
  constructor
  · exact (hk.integrable_indicator measurableSet_Ioi).integrableOn
  rw [posReal,setIntegral_indicator measurableSet_Ioi,inter_eq_self_of_subset_right hs]
  unfold k
  rw [integral_sub hi (hj.const_mul _),integral_const_mul]
  unfold f weight G
  rw [integral_Ioi_rpow_of_lt (by norm_num) hd,integral_Ioi_rpow_of_lt (by norm_num) hd,
    posPow_of_nonneg _ hd.le]
  norm_num
  have hh : d^(-(5/4):ℝ)*d=d^(-(1/4):ℝ) := by
    rw [←Real.rpow_add_one hd.ne'];norm_num
  linarith

def hit (r x t : ℝ) := (Ioc x (x+r)).indicator (fun _ => (1:ℝ)) t

theorem hit_meas {α : Type*} [MeasurableSpace α] {r x t : α → ℝ}
    (hr : Measurable r) (hx : Measurable x) (ht : Measurable t) :
    Measurable (fun a => hit (r a) (x a) (t a)) := by
  let S := {a | x a < t a ∧ t a ≤ x a + r a}
  have hs : MeasurableSet S := (measurableSet_lt hx ht).inter (measurableSet_le ht (hx.add hr))
  convert (measurable_const (a:=(1:ℝ))).indicator hs using 1

theorem hit_nonneg (r x t : ℝ) : 0 ≤ hit r x t :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem hit_le (r x t : ℝ) : hit r x t ≤ 1 := by
  unfold hit indicator;split <;> norm_num

theorem overlap (r t u : ℝ) :
    Integrable (fun x => hit r x t * hit r x u) ∧
    (∫ x, hit r x t * hit r x u) = tent |t-u| r := by
  let S := Ico (max t u-r) (min t u)
  have he : (fun x => hit r x t * hit r x u) = S.indicator (fun _ => (1:ℝ)) := by
    ext x
    have hs : x ∈ S ↔ t ∈ Ioc x (x+r) ∧ u ∈ Ioc x (x+r) := by
      simp only [S,mem_Ico,sub_le_iff_le_add,max_le_iff,lt_min_iff,mem_Ioc]
      tauto
    by_cases ht : t ∈ Ioc x (x+r) <;> by_cases hu : u ∈ Ioc x (x+r) <;>
      simp [hit,indicator,hs,ht,hu]
  rw [he]
  constructor
  · apply IntegrableOn.integrable_indicator _ measurableSet_Ico
    exact integrableOn_const measure_Ico_lt_top.ne
  rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one]
  unfold tent
  rw [Real.volume_real_Ico]
  congr 1
  rcases le_total t u with h|h
  · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
  · rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring

end Impact.Moving
