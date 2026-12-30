import Impact.Moving.Norm
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
/-! An interval differentiation argument for the quadratic averages.
The intervals shrink to their centers. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

def middle (f : ℝ → ℝ) (r x : ℝ) := avg f r (x-r/2)

variable {f : ℝ → ℝ} {r h : ℝ}

theorem middle_eq (hr : 0 < r) (f : ℝ → ℝ) (x : ℝ) :
    middle f r x = ⨍ t in Metric.closedBall x (r/2), f t := by
  rw [middle,avg,box,Real.closedBall_eq_Icc,setAverage_eq,Real.volume_real_Icc,
    integral_Icc_eq_integral_Ioc,show x-r/2+r=x+r/2 by ring,
    show x+r/2-(x-r/2)=r by ring,max_eq_left hr.le,smul_eq_mul,div_eq_inv_mul]

theorem points (hf : Integrable f) :
    ∀ᵐ x : ℝ, Tendsto (fun r => middle f r x) (𝓝[>] 0) (𝓝 (f x)) := by
  have hl : Tendsto (fun r : ℝ => r/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      (show Tendsto (fun r : ℝ => r/2) (𝓝 0) (𝓝 (0/2 : ℝ)) from
        tendsto_id.div_const _)),by
          filter_upwards [self_mem_nhdsWithin] with r hr
          exact half_pos (show 0 < r from hr)⟩
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average hf.locallyIntegrable] with x hx
  apply ((hx.comp (Besicovitch.tendsto_filterAt volume x)).comp hl).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (middle_eq hr _ _).symm

theorem avg_bound {C : ℝ} (hf : Relax.Field C f) (hr : 0 < r) (x : ℝ) :
    |avg f r x| ≤ C := by
  rw [avg,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  let d : Cell := ⟨x,x+r,lt_add_of_pos_right _ hr⟩
  have hi : IntegrableOn (fun _ => C) d.dom := integrableOn_const measure_Ioc_lt_top.ne
  have hj : IntegrableOn f d.dom := hi.mono' hf.meas.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs];exact hf.bound t)
  have hb : d.mass (fun _ => C) = C*r := by rw [d.mass_const];unfold Cell.len d;ring
  exact abs_integral_le_integral_abs.trans
    ((integral_mono hj.abs hi hf.bound).trans_eq hb)

theorem Held.sq_lim (hf : Held f) :
    Tendsto (fun r => sq (avg f r)) (𝓝[>] 0) (𝓝 (sq f)) := by
  obtain ⟨C,hC⟩ := hf.nice
  let b := (Icc (-1:ℝ) 2).indicator (fun _ => C^2)
  have hi : Integrable b := (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator
    measurableSet_Icc
  have hh : Tendsto (fun r => sq (middle f r)) (𝓝[>] 0) (𝓝 (sq f)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F:=fun r x => (middle f r x)^2)
      (f:=fun x => f x^2) b _ _ hi
    · exact (points hf.ig).mono fun _ ht => ht.pow _
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hp : 0 < r := hr
      exact ((((hf.box_cont hp.le).comp (continuous_id.sub continuous_const)).div_const r).pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hr h1
      have hp : 0 < r := hr
      have hu : r < 1 := h1
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_pow]
      by_cases hx : x ∈ Icc (-1:ℝ) 2
      · rw [show b x = C^2 from indicator_of_mem hx _]
        exact pow_le_pow_left₀ (abs_nonneg _) (avg_bound hC hp _) _
      · rw [show b x = 0 from indicator_of_notMem hx _]
        have h0 : x-r/2 ∉ Icc (-r) 1 := by
          intro he
          exact hx ⟨by linarith [he.1],by linarith [he.2]⟩
        rw [middle,avg,hf.box_out h0];norm_num
  have he (r : ℝ) : sq (middle f r) = sq (avg f r) := by
    simpa only [sq,middle,sub_eq_add_neg] using
      integral_add_right_eq_self (μ:=volume) (fun x => (avg f r x)^2) (-(r/2))
  simpa only [he] using hh

end Impact.Moving
