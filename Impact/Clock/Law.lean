import Impact.Clock.Price
/-! Conservation identity, valid at every position. In particular both
endpoint minimum prices equal three quarters of the total impact. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

variable {m : ℝ → Mix} {M c L : ℝ}

theorem front_int {f : ℝ → ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ t, front c t*f t ∂μ) = ∫ t in (0:ℝ)..c, f t := by
  have he : (fun t => front c t*f t) = (Iic c).indicator f := by
    ext t;simp only [front,indicator,mem_Iic];split <;> simp
  rw [he,integral_indicator measurableSet_Iic,intervalIntegral.integral_of_le hc.1]
  unfold μ
  rw [Measure.restrict_restrict measurableSet_Iic,inter_comm]
  change (∫ t in Ioc (0:ℝ) 1 ∩ Iic c, f t) = _
  rw [Ioc_inter_Iic,inf_eq_right.mpr hc.2]

theorem law (hm : Schedule M m) (hz : I m+threshold*(A m+B m) = 0)
    (hab : A m = B m) (hl : Proper m L) (hc : c ∈ Icc (0:ℝ) 1) :
    4*least m L M c = flux m c + 3*I m := by
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      torque m u + 3*u*I m = 4*(∫ t in (0:ℝ)..u, least m L M t) := by
    rw [←balance hm hz hab hu,←front_int hu]
    congr 1
    apply integral_congr_ae
    filter_upwards [exact_price hm hl] with t ht
    rw [ht]
  have hh := ct hm L
  have hd := (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 c)
    (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt).const_mul 4
  have hg : HasDerivAt (fun u => torque m u + 3*u*I m) (flux m c + 3*I m) c := by
    simpa using (torque_deriv hm c).add
      (((hasDerivAt_id' c).const_mul 3).mul_const (I m))
  have hu := uniqueDiffOn_Icc zero_lt_one c hc
  exact ((hd.hasDerivWithinAt.congr he (he c hc)).derivWithin hu).symm.trans
    (hg.hasDerivWithinAt.derivWithin hu)

theorem global_le (hm : Schedule M m) (hl : Proper m L) (hc : c ∈ Icc (0:ℝ) 1) (z : ℝ) :
    least m L M c ≤ localH m L c z := by
  have hy := cf hm L
  have hq := cb hm
  have hh : Continuous (fun t => localH m L t z) := by unfold localH H;fun_prop
  have he : (fun t => min (least m L M t) (localH m L t z)) =ᵐ[μ] least m L M := by
    filter_upwards [hl,ae_restrict_mem unit.meas] with t h ht
    apply min_eq_left
    have hp : localH m L t = H (past (Z m) t+L) (future (X m) t) := by
      ext;rw [localH,forward,backward,clip_eq (unit.sub ht)]
    rw [least,hp,(lowest h (hm.buy.cap t) (hm.sell.cap t)).csInf_eq]
    exact h z
  have ht := ct hm L
  have hh' := ht.min hh
  have ha := (Measure.eqOn_Ioc_of_ae_eq volume (a:=(0:ℝ)) (b:=1) he
    hh'.continuousOn ht.continuousOn).closure hh' ht
  rw [closure_Ioc zero_lt_one.ne] at ha
  exact min_eq_left_iff.mp (ha hc)

theorem global_min (hm : Schedule M m) (hl : Proper m L) (hc : c ∈ Icc (0:ℝ) 1) :
    ∃ r, |r| ≤ M ∧ Wins (forward m L c) (backward m c) r ∧
       H (forward m L c) (backward m c) r = least m L M c := by
  have hm0 := (m 0).buy.zn.trans (hm.buy.cap 0)
  have h0 : (-M) ≤ M := by linarith
  have hh : Continuous (localH m L c) := by unfold localH H;fun_prop
  obtain ⟨r,hr,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h0) hh.continuousOn
  have he : IsLeast (localH m L c '' Icc (-M) M) (localH m L c r) := by
    refine ⟨⟨r,hr,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact h ht
  have he' : localH m L c r = least m L M c := he.csInf_eq.symm
  exact ⟨r,abs_le.mpr hr,fun z => he'.trans_le (global_le hm hl hc z),he'⟩

theorem back_one (m : ℝ → Mix) : backward m 1 = 0 := by
  rw [backward,clip_eq (right_mem_Icc.mpr zero_le_one),future,Cell.mass]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem unit.meas] with t ht
  rw [G_zero (sub_nonpos.mpr (show t ≤ 1 from ht.2)),zero_mul]
  rfl

theorem front_zero (m : ℝ → Mix) (L : ℝ) : forward m L 0 = L := by
  rw [forward,clip_eq (left_mem_Icc.mpr zero_le_one),past,Cell.mass]
  apply add_eq_right.mpr
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem unit.meas] with t ht
  rw [G_zero (sub_nonpos.mpr (show 0 ≤ t from ht.1.le)),zero_mul]
  rfl

end Impact.Clock
