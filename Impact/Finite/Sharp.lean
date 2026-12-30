import Impact.Finite.Model
/-! The sharp quotient is strict, even for unbounded rates under the
finite-energy hypothesis. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.FiniteRate
open Strict Relax

variable {v : ℝ → ℝ}

theorem calibrated (hv : Sq v) (hb : unit.mass v = 0)
    (hc : energy v = size v) (hn : 0 < size v) :
    0 < triangle v + threshold*(Ritter.A v+Ritter.B v) := by
  let w := hv.1.mk v
  have he : v =ᵐ[μ] w := hv.1.ae_eq_mk
  have hw : Scaled w := ⟨hv.1.measurable_mk,MemLp.ae_eq he hv,(integral_congr_ae he).symm.trans hb,
    (energy_eq he).symm.trans (hc.trans (size_eq he))⟩
  have hi := hw.positive (hn.trans_eq (size_eq he))
  change 0 < impact w + threshold*(energy w+size w) at hi
  rwa [←impact_eq he,triangle_eq hv,←energy_eq he,←size_eq he,←A_energy,←B_size] at hi

theorem sharp (hv : Sq v) (hb : (∫ t in (0:ℝ)..1, v t) = 0) (hn : ¬v =ᵐ[μ] 0) :
    -triangle v < 2*threshold*(Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v)) := by
  obtain ⟨hA,hB⟩ := nonzero hv hn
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
    unfold Ritter.dilate;rw [Cell.mass_mul,hz,mul_zero]
  have hs : energy (Ritter.dilate (b/a) v) = size (Ritter.dilate (b/a) v) := by
    rw [←A_energy,←B_size,Ritter.A_mul,Ritter.B_mul,←ea,←eb]
    field_simp
  have hd : 0 < size (Ritter.dilate (b/a) v) := by
    rw [←B_size,Ritter.B_mul];positivity
  have hx := calibrated hu hh hs hd
  rw [Ritter.triangle_mul hk.le,Ritter.A_mul,Ritter.B_mul,←ea,←eb] at hx
  have he : (b/a)^3 * triangle v + threshold*((b/a)^4*a^2+(b/a)^2*b^2) =
      (b/a)^3 * (triangle v + 2*threshold*(a*b)) := by field_simp;ring
  rw [he] at hx
  change -triangle v < 2*threshold*(a*b)
  linarith only [pos_of_mul_pos_right hx (pow_pos hk 3).le]

theorem unequal {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hs : threshold^2 ≤ η*σ)
    (hv : Sq v) (hb : (∫ t in (0:ℝ)..1, v t) = 0) (hn : ¬v =ᵐ[μ] 0) :
    0 < triangle v + η*Ritter.A v + σ*Ritter.B v := by
  obtain ⟨ha,hb'⟩ := nonzero hv hn
  rw [←A_energy] at ha
  rw [←B_size] at hb'
  have hx : 2*threshold*(Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v)) ≤
      η*Ritter.A v+σ*Ritter.B v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb'.le]
    linarith only [mul_le_mul_of_nonneg_right hs (mul_pos ha hb').le,
      sq_nonneg (η*Ritter.A v-σ*Ritter.B v)]
  linarith only [sharp hv hb hn,hx]

theorem strict {s : ℝ} (hs : threshold ≤ s)
    (hv : Sq v) (hb : (∫ t in (0:ℝ)..1, v t) = 0) (hn : ¬v =ᵐ[μ] 0) :
    0 < triangle v + s*(Ritter.A v+Ritter.B v) := by
  have hp := Ritter.strict_pos.trans_le hs
  have ht := unequal hp hp ((pow_le_pow_left₀ threshold_nn hs 2).trans_eq (sq s)) hv hb hn
  linarith only [ht]

end Impact.FiniteRate
