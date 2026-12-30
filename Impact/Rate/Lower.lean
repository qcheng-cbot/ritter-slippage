import Impact.Rate.Uniform
/-! Undo the velocity normalization while retaining the same blocks. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax
open Strict FiniteRate

def GapBound (c : ℝ) := 0 < c ∧ c < 1/20000 ∧ ∀ M : ℕ, 0 < M →
  ∀ v, Scaled v → Bins.Blocks v M →
    0 ≤ impact v+2*(threshold-c/power M)*Strict.size v

variable {M : ℕ} {v : ℝ → ℝ} {c η σ : ℝ}

theorem GapBound.nonneg (h : GapBound c) (hM : 0 < M) :
    0 ≤ threshold-c/power M := by
  linarith only [Witness.lower,(unit_gap h.1 h.2.1 hM).2.2]

theorem GapBound.quotient (h : GapBound c) (hM : 0 < M)
    (hB : Bins.Blocks v M) (hv : trips v) :
    -triangle v ≤ 2*(threshold-c/power M)*(Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v)) := by
  by_contra! hn
  have hnz : ¬v =ᵐ[μ] 0 := by
    intro hz
    obtain ⟨ht,ha,_⟩ := zero_case hv.1 hz
    simp [ht,ha] at hn
  obtain ⟨hA,hb⟩ := nonzero hv.1 hnz
  rw [←A_energy] at hA
  rw [←B_size] at hb
  let a := Real.sqrt (Ritter.A v)
  let b := Real.sqrt (Ritter.B v)
  have pa : 0 < a := Real.sqrt_pos.2 hA
  have pb : 0 < b := Real.sqrt_pos.2 hb
  have ea : a^2 = Ritter.A v := Real.sq_sqrt hA.le
  have eb : b^2 = Ritter.B v := Real.sq_sqrt hb.le
  have hk := div_pos pb pa
  let u := Ritter.dilate (b/a) v
  have hu : Sq u := hv.1.const_mul _
  have hh : unit.mass u = 0 := by
    have hz : unit.mass v = 0 := (unit.mass_eq v).trans hv.2
    unfold u Ritter.dilate
    rw [Cell.mass_mul,hz,mul_zero]
  have hs : Strict.energy u = Strict.size u := by
    rw [←A_energy,←B_size,Ritter.A_mul,Ritter.B_mul,←ea,←eb]
    field_simp
  let w := hu.1.mk u
  have he : u =ᵐ[μ] w := hu.1.ae_eq_mk
  have hw : Scaled w := ⟨hu.1.measurable_mk,MemLp.ae_eq he hu,(integral_congr_ae he).symm.trans hh,
    (FiniteRate.energy_eq he).symm.trans (hs.trans (size_eq he))⟩
  have hx := h.2.2 M hM w hw (transport (blocks_scaled hB _) he)
  rw [←impact_eq he,←size_eq he,triangle_eq hu,←B_size,Ritter.triangle_mul hk.le,Ritter.B_mul,
    ←eb] at hx
  have hf (s : ℝ) : (b/a)^3 * triangle v + 2*s*((b/a)^2*b^2) =
      (b/a)^3 * (triangle v + 2*s*(a*b)) := by field_simp
  rw [hf] at hx
  have hl := nonneg_of_mul_nonneg_right hx (pow_pos hk 3)
  change 2*(threshold-c/power M)*(a*b) < -triangle v at hn
  linarith only [hn,hl]

theorem GapBound.safe (h : GapBound c) (hM : 0 < M) (hB : Bins.Blocks v M) (hv : trips v) :
    0 ≤ triangle v+(threshold-c/power M)*(Ritter.A v+Ritter.B v) := by
  by_contra! hh
  exact (h.quotient hM hB hv).not_gt
    (Bins.shared (unit_gap h.1 h.2.1 hM).2.2 le_rfl hh)

theorem GapBound.product (h : GapBound c) (hM : 0 < M)
    (hη : 0 < η) (hσ : 0 < σ) (hp : (threshold-c/power M)^2 ≤ η*σ)
    (hB : Bins.Blocks v M) (hv : trips v) :
    0 ≤ triangle v + η*Ritter.A v + σ*Ritter.B v := by
  by_contra! hh
  exact (h.quotient hM hB hv).not_gt (Bins.fees hη hσ hp hh)

end Impact.Rate

