import Impact.Whole.Dense
import Impact.Whole.VolumeTest
import Impact.Choice.Ordinary
/-! A scale-free obstruction to negative cost near the threshold.
There is no boundedness or continuity assumption on the input. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Strict Choice Relax FiniteRate

variable {v : ℝ → ℝ} {r q : ℝ}

theorem ordinary_point (v : ℝ → ℝ) (t : ℝ) (hp : Pass r |q|) :
    |v t| ≤ r + 1.05*(v t^2-|v t|) + 6.35*(0.049*|v t| + root (v t)*q) +
      6.5*(q^2/2 - v t*q) := by
  obtain ⟨hx,hz,ha,hb,-⟩ := ordinary_fields v
  have h : volumeRate (ordinary v) t ≤ r +
      1.05*(square (ordinary v) t-volumeRate (ordinary v) t) +
      6.35*(0.049*volumeRate (ordinary v) t + Z (ordinary v) t*q) +
      6.5*(q^2/2 - X (ordinary v) t*q) := volume_point (ordinary v t) hp
  rwa [hx,hz,ha,hb] at h

theorem ordinary_total (hv : Sq v) (hp : ∀ t ∈ unit.dom, Pass r |future v t|) :
    size v ≤ r + 1.05*(Strict.energy v-size v) + 6.35*(0.049*size v+impact v) := by
  have he := dissipation_l2 hv
  have hh := future_l2 hv
  have ha := hv.integrable_sq
  have hb := (integr hv).abs
  have hi := FiniteRate.backward hv (signed hv)
  have hc := ha.sub' hb
  have hd : Integrable (fun t => 0.049*|v t|+root (v t)*future v t) μ := (hb.const_mul 0.049).add hi.1
  have hf := (hh.integrable_sq.div_const 2).sub' (show Integrable (fun t => v t*future v t) μ from hv.integrable_mul hh)
  have hg : Integrable (fun t => r + 1.05*(v t^2-|v t|)) μ := (integrable_const (μ:=μ) r).add (hc.const_mul 1.05)
  have hj : Integrable (fun t => r+1.05*(v t^2-|v t|)+6.35*(0.049*|v t|+root (v t)*future v t)) μ := hg.add (hd.const_mul 6.35)
  have hk : size v ≤ unit.mass (fun t =>
      r + 1.05*(v t^2-|v t|) + 6.35*(0.049*|v t| + root (v t)*future v t) +
      6.5*((future v t)^2/2 - v t*future v t)) := by
    apply integral_mono_ae hb (hj.add (hf.const_mul 6.5))
    filter_upwards [ae_restrict_mem unit.meas] with t ht
    exact ordinary_point v t (hp t ht)
  rw [add_mass hj (hf.const_mul 6.5),
      add_mass hg (hd.const_mul 6.35),add_mass (integrable_const _) (hc.const_mul 1.05),
      Cell.mass_const,unit_len,one_mul,Cell.mass_mul,Cell.mass_mul,Cell.mass_mul,
      sub_mass ha hb,add_mass (hb.const_mul 0.049) hi.1,Cell.mass_mul,
      sub_mass (hh.integrable_sq.div_const 2) (show Integrable (fun t => v t*future v t) μ from hv.integrable_mul hh)] at hk
  have hw : unit.mass (fun t => future v t^2/2) = Strict.energy (future v)/2 :=
    integral_div _ _
  rw [hw,←hi.2] at hk
  change size v ≤ r + 1.05*(Strict.energy v-size v) + 6.35*(0.049*size v+impact v) +
      6.5*(Strict.energy (future v)/2 - Gap.prodI v (future v)) at hk
  linarith only [he,hk]

theorem small (hv : Scaled v) (hc : impact v + 0.049*size v < 0) :
    size v < 3/4 := by
  have hq (t) (ht : t ∈ unit.dom) : future v t ^ 2 ≤ 0.817*size v := by
    rw [←hv.eq]
    have hr : Real.sqrt (2/3) ≤ 0.817 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact (projected_l2 hv.sq hv.bal (unit.sub ht)).trans
      (mul_le_mul_of_nonneg_right hr (energy_nn _))
  have h2 : size v ≤ 0.85 := by
    have he := ordinary_total (r:=0.85) hv.sq (fun t ht => Or.inl ⟨rfl,?_⟩)
    · linarith only [he,hc,hv.eq]
    · apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs]
      linarith only [hq t ht,hv.le_one]
  have he := ordinary_total (r:=0.75) hv.sq (fun t ht => Or.inr ⟨rfl,?_⟩)
  · linarith only [he,hc,hv.eq]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [hq t ht,h2]

theorem normalized (hv : Sq v) (hb : unit.mass v = 0)
    (hc : Strict.energy v = size v) (hn : triangle v + 0.049*Ritter.B v < 0) :
    Ritter.B v < 3/4 := by
  let w := hv.1.mk v
  have he : v =ᵐ[μ] w := hv.1.ae_eq_mk
  have hw : Scaled w := ⟨hv.1.measurable_mk,MemLp.ae_eq he hv,(integral_congr_ae he).symm.trans hb,
    (energy_eq he).symm.trans (hc.trans (size_eq he))⟩
  rw [B_size,size_eq he]
  apply small hw
  rwa [←impact_eq he,triangle_eq hv,←size_eq he,←B_size]

theorem concentration (hv : Sq v) (hb : (∫ t in (0:ℝ)..1, v t) = 0)
    (hn : -triangle v > 0.049*(Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v))) :
    4*(Ritter.B v)^2 < 3*Ritter.A v := by
  have hnz : ¬v =ᵐ[μ] 0 := by
    intro hz
    obtain ⟨ht,ha,_⟩ := zero_case hv hz
    simp [ht,ha] at hn
  obtain ⟨hA,hB⟩ := nonzero hv hnz
  rw [←A_energy] at hA
  rw [←B_size] at hB
  let a := Real.sqrt (Ritter.A v)
  let b := Real.sqrt (Ritter.B v)
  have pa : 0 < a := Real.sqrt_pos.2 hA
  have pb : 0 < b := Real.sqrt_pos.2 hB
  have ea : a^2 = Ritter.A v := Real.sq_sqrt hA.le
  have eb : b^2 = Ritter.B v := Real.sq_sqrt hB.le
  have hk := div_pos pb pa
  have hu : Sq (Ritter.dilate (b/a) v) := hv.const_mul _
  have hh : unit.mass (Ritter.dilate (b/a) v) = 0 := by
    have hz : unit.mass v = 0 := (unit.mass_eq v).trans hb
    unfold Ritter.dilate
    rw [Cell.mass_mul,hz,mul_zero]
  have hs : Strict.energy (Ritter.dilate (b/a) v) = size (Ritter.dilate (b/a) v) := by
    rw [←A_energy,←B_size,Ritter.A_mul,Ritter.B_mul,←ea,←eb]
    field_simp
  have hx : triangle (Ritter.dilate (b/a) v) + 0.049*Ritter.B (Ritter.dilate (b/a) v) < 0 := by
    rw [Ritter.triangle_mul hk.le,Ritter.B_mul,←eb]
    have he : (b/a)^3 * triangle v + 0.049*((b/a)^2*b^2) =
        (b/a)^3 * (triangle v + 0.049*(a*b)) := by field_simp
    rw [he]
    apply mul_neg_of_pos_of_neg (pow_pos hk 3)
    change 0.049*(a*b) < -triangle v at hn
    linarith only [hn]
  have he := normalized hu hh hs hx
  rw [Ritter.B_mul,←eb] at he
  rw [←eb,←ea]
  field_simp at he
  linarith only [he]

theorem concentration_fee {s : ℝ} (hs : 0.0245 ≤ s)
    (hv : Sq v) (hb : (∫ t in (0:ℝ)..1, v t) = 0)
    (hn : triangle v + s*(Ritter.A v + Ritter.B v) < 0) :
    4*(Ritter.B v)^2 < 3*Ritter.A v := by
  have ha : 0 ≤ Ritter.A v := A_energy v ▸ energy_nn _
  have he : 0 ≤ Ritter.B v := B_size v ▸ size_nn _
  apply concentration hv hb
  have hh := sq_nonneg (Real.sqrt (Ritter.A v)-Real.sqrt (Ritter.B v))
  rw [sub_sq,Real.sq_sqrt ha,Real.sq_sqrt he] at hh
  linarith only [hn,hh,mul_le_mul_of_nonneg_right hs (add_nonneg ha he)]

theorem variance_id (hv : Sq v) :
    (∫ t in (0:ℝ)..1, (|v t|-Ritter.B v)^2) = Ritter.A v - (Ritter.B v)^2 := by
  refine (unit.mass_eq _).symm.trans ?_
  rw [A_energy,B_size]
  have he : (fun t => (|v t|-size v)^2) =
      (fun t => (v t)^2 - (2*size v)*|v t| + (size v)^2) := by
    ext t
    rw [sub_sq,sq_abs]
    ring
  have hb := (integr hv).abs
  rw [he,add_mass (hv.integrable_sq.sub' (hb.const_mul (2*size v))) (integrable_const _),
    sub_mass hv.integrable_sq (hb.const_mul (2*size v)),Cell.mass_const,unit_len,Cell.mass_mul]
  change Strict.energy v - (2*size v)*size v + 1*(size v)^2 = _
  ring

theorem deviation {s : ℝ} (hs : 0.0245 ≤ s)
    (hv : Sq v) (hb : (∫ t in (0:ℝ)..1, v t) = 0)
    (hn : triangle v + s*(Ritter.A v + Ritter.B v) < 0) :
    Ritter.B v / Real.sqrt 3 <
      Real.sqrt (∫ t in (0:ℝ)..1, (|v t|-Ritter.B v)^2) := by
  rw [variance_id hv]
  have hh := concentration_fee hs hv hb hn
  apply Real.lt_sqrt_of_sq_lt
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  linarith only [hh]

end Impact.Whole
