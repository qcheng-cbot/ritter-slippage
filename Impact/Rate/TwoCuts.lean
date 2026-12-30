import Impact.Rate.Midpoint
/-! The insertion argument costs at most a fixed constant times h
and four times the trader's excess at the infinite-dimensional optimum. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {v : ℝ → ℝ} {c h : ℝ} {I : Cell}

theorem expense_cap (hv : Relax.Field 512 v) : expense v ≤ 262656 := by
  have hl : unit.mass (fun t => v t ^ 2) ≤ unit.mass (fun _ => 512^2) :=
    integral_mono (hv.power 2).ig (Nice.const _).ig (fun t =>
      (le_abs_self _).trans ((hv.power 2).bound t))
  have hr : unit.mass (fun t => |v t|) ≤ unit.mass (fun _ => 512) :=
    integral_mono hv.ig.abs (Nice.const _).ig hv.bound
  simp only [Cell.mass_const,unit_len,one_mul] at hl hr
  unfold expense
  linarith only [hl,hr]

theorem insert_value (hv : Held v) (hm : Relax.Field 512 v)
    (hh : 0 ≤ h) (hc : c ∈ unit.dom) :
    factor h * excess (insertGap h c v) ≤ excess v + 200000*h := by
  have hp : pay h ≤ 1+h := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ 1+h by linarith) (by norm_num : (3:ℝ)/4 ≤ 1)
  have he : factor h * (threshold * expense (insertGap h c v)) =
      pay h * (threshold * expense v) := by
    rw [factor,←insert_expense hv hh c]
    ring
  have hx : threshold * expense v ≤ (2/3)*262656 :=
    mul_le_mul threshold_basic (expense_cap hm) (expense_nn _) (by norm_num)
  have hn := mul_nonneg threshold_nn (expense_nn v)
  have hl := (change_impact hv (hold_drive hv) hh c).trans_le
    (cross_bound hm (root_bound hm) hc hh)
  change factor h * (form _ _ _ (drive (insertGap h c v)) + _) ≤
    (form _ _ _ (drive v) + _) + _
  rw [mul_add,he,drive_insert hh]
  linarith only [hl,mul_le_mul_of_nonneg_right hp hn,mul_le_mul_of_nonneg_left hx hh,hh]

structure Interior (I : Cell) (h : ℝ) : Prop where
  pos : 0 < h
  left : h ≤ I.a
  right : I.b ≤ 1

theorem Interior.mono (hi : Interior I h) {r : ℝ} (hr : 0 < r) (hrh : r ≤ h) :
    Interior I r := ⟨hr,hrh.trans hi.left,hi.right⟩
theorem Interior.lo (hi : Interior I h) : I.a ∈ unit.dom :=
  ⟨hi.pos.trans_le hi.left,I.lt.le.trans hi.right⟩
theorem Interior.hi (hi : Interior I h) : I.b ∈ unit.dom :=
  ⟨(hi.pos.trans_le hi.left).trans I.lt,hi.right⟩
theorem Interior.inside (hi : Interior I h) : I.dom ⊆ unit.dom :=
  Ioc_subset_Ioc hi.lo.1.le hi.right
theorem Interior.held (hi : Interior I h) (hv : Nice v) : Held (clipTo I v) :=
  ⟨hv.ind I.meas,fun _ ht => indicator_of_notMem (fun h => ht (hi.inside h)) _⟩

theorem Interior.translated (hi : Interior I h) (hv : Nice v) :
    Held (diff (clipTo I v) h) := by
  have he := hi.held hv
  refine ⟨(nice_shift he.nice h).sub he.nice,fun t ht => ?_⟩
  have hn : t+h ∉ I.dom := by
    intro hh
    have ha := hi.left
    have hb := hi.right
    have hp := hi.pos
    exact ht ⟨by change 0 < t;linarith [hh.1],by change t ≤ 1;linarith [hh.2]⟩
  rw [diff,he.off t ht,clipTo,indicator_of_notMem hn,sub_zero]

theorem two_cuts (hv : Held v) (hm : Relax.Field 512 v)
    (hb : unit.mass v=0) (hi : Interior I h) :
    form unit unit (diff (clipTo I v) h) (diff (clipTo I (drive v)) h) ≤
      4*excess v + 800000*h := by
  have hh := hi.pos.le
  have hp := pure_midpoint (nice_insert hv hh I.b) (nice_insert hv hh I.a)
    (insert_balanced hv hb hh _) (insert_balanced hv hb hh _)
  simp only [drive_insert hh] at hp
  rw [change_cut hh,change_cut hh] at hp
  have hq := mul_le_mul_of_nonneg_left hp (factor_pos hh).le
  rw [same_form (hi.translated hv.nice) (hi.translated (hold_drive hv).nice) hh le_rfl] at hq
  linarith only [hq,insert_value hv hm hh hi.lo,insert_value hv hm hh hi.hi]

end Impact.Rate

