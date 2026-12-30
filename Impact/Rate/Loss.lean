import Impact.Rate.Cuts
/-! Only origins in the edge strips can see cancellation of opposite signs. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {M : ℕ} {v : ℝ → ℝ} {r t : ℝ} {I : Cell}

def countAt (z : Fin M → ℝ) (r t : ℝ) := ∑ i, stripAt (z i) r t

theorem count_nn (z : Fin M → ℝ) (r t : ℝ) : 0 ≤ countAt z r t :=
  Finset.sum_nonneg fun _ _ => strip_nn _ _ _

theorem count_ge (z : Fin M → ℝ) (h : ¬avoids z r t) : 1 ≤ countAt z r t := by
  unfold avoids at h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have he : stripAt (z i) r t = 1 := indicator_of_mem hi _
  rw [←he]
  exact Finset.single_le_sum (f:=fun i => stripAt (z i) r t)
    (fun _ _ => strip_nn _ _ _) (Finset.mem_univ i)

theorem count_ig (z : Fin M → ℝ) (hr : 0 < r) :
    Integrable (countAt z r) ∧ (∫ t, countAt z r t) = M*r := by
  have hh : ∀ i ∈ (Finset.univ : Finset (Fin M)), Integrable (stripAt (z i) r) :=
    fun _ _ => strip_ig _ _
  refine ⟨integrable_finset_sum _ hh,?_⟩
  unfold countAt
  rw [integral_finset_sum _ hh]
  simp only [strip_total _ hr.le,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem avg_ig (hv : Held v) (hr : 0 < r) : Integrable (avg v r) := by
  apply (volume_check hv hr).1.mono'
    ((hv.box_cont hr.le).measurable.div_const _).aestronglyMeasurable
  filter_upwards with t
  simp only [Real.norm_eq_abs,avg,abs_div,abs_of_pos hr]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs hr.le

theorem lost_le (hv : Relax.Field 512 v) (hB : Bins.Blocks v M)
    (hi : I.dom ⊆ unit.dom) (hr : 0 < r) :
    I.mass (mag v) ≤ (∫ t, |avg (clipTo I v) r t|) + 512*(M*r) := by
  obtain ⟨z,hz⟩ := on_block hB hi
  have ha := bounded_clip hv I
  have hh : Held (clipTo I v) :=
    ⟨⟨_,ha⟩,fun _ ht => indicator_of_notMem (fun h => ht (hi h)) _⟩
  obtain ⟨hj,he⟩ := volume_check hh hr
  obtain ⟨hk,hk'⟩ := count_ig z hr
  rw [←volume_clip hi,←he,←hk',←integral_const_mul,←integral_add (avg_ig hh hr).abs (hk.const_mul _)]
  apply integral_mono hj ((avg_ig hh hr).abs.add (hk.const_mul _))
  intro t
  simp only [Pi.add_apply]
  by_cases h : avoids z r t
  · rw [hz r t hr h]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (count_nn _ _ _))
  linarith only [avg_cap ha hr t,count_ge z h,abs_nonneg (avg (clipTo I v) r t)]

end Impact.Rate

