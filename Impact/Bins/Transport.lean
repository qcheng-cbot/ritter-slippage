import Impact.Bins.Uniform
/-! Actual durations, including those on the negative side, are
unchanged by modifying representatives or rescaling the speed unit. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

variable {v w : ℝ → ℝ} {k ε η : ℝ} {N : ℕ}

theorem mark_mul (hk : 0 < k) (A e y : ℝ) :
    mark (k*A) e (k*y) = mark A e y := by
  have h : band (k*A) e (k*y) ↔ band A e y := by
    unfold band
    rw [←mul_sub,abs_mul,abs_of_pos hk,mul_left_comm e k,
      mul_lt_mul_iff_right₀ hk,mul_pos_iff_of_pos_left hk]
  unfold mark
  split <;> split <;> tauto

theorem time_pull {C : Cell} (hc : C.dom ⊆ unit.dom)
    (hk : 0 < k) (hw : v =ᵐ[μ] (fun t => k*w t)) (A e : ℝ) :
    time C w A e = time C v (k*A) e := by
  have hh : v =ᵐ[volume.restrict C.dom] fun t => k*w t := by
    simpa only [μ,Measure.restrict_restrict_of_subset hc] using
      (ae_restrict_of_ae (s:=C.dom) hw)
  apply integral_congr_ae
  filter_upwards [hh] with t ht
  rw [ht,mark_mul hk]

theorem Site.pull (h : Site w 1 N ε η) (hk : 0 < k)
    (hw : v =ᵐ[μ] fun t => k*w t) : Site v k N ε η := by
  obtain ⟨l,d,hd,a,b,e,p,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  refine ⟨l,d,hd,a,b,e,p,h1,h2,h3,h4,h5,h6,h7,h8,h9,fun i => ?_⟩
  have ht := bin_inside h1 h2 hd i
  have hx : -v =ᵐ[μ] fun t => k*(-w) t := by
    filter_upwards [hw] with t hh
    simp only [Pi.neg_apply,hh,mul_neg]
  unfold Together
  rw [← time_pull ht hk hw,← time_pull ht hk hx]
  simpa only [Together,one_mul] using h10 i

def benchmark (v : ℝ → ℝ) := Ritter.A v/Ritter.B v

theorem promote (h : ∀ w, Scaled w →
      impact w+2*(threshold-η)*size w < 0 → Site w 1 N ε η)
    (hv : Sq v) (hb : (∫ t in (0:ℝ)..1, v t) = 0)
    (hn : -triangle v > 2*(threshold-η)*(Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v))) :
    0 < benchmark v ∧ Site v (benchmark v) N ε η := by
  have hnz : ¬v =ᵐ[μ] 0 := by
    intro hz
    obtain ⟨ht,ha,_⟩ := zero_case hv hz
    simp [ht,ha] at hn
  obtain ⟨hA,hB⟩ := nonzero hv hnz
  rw [←A_energy] at hA
  rw [←B_size] at hB
  have hc : 0 < benchmark v := div_pos hA hB
  let a := Real.sqrt (Ritter.A v)
  let b := Real.sqrt (Ritter.B v)
  have pa : 0 < a := Real.sqrt_pos.2 hA
  have pb : 0 < b := Real.sqrt_pos.2 hB
  have ea : a^2 = Ritter.A v := Real.sq_sqrt hA.le
  have eb : b^2 = Ritter.B v := Real.sq_sqrt hB.le
  have hk := div_pos pb pa
  let u := Ritter.dilate (b/a) v
  have hu : Sq u := hv.const_mul _
  have hh : unit.mass u = 0 := by
    have hz : unit.mass v = 0 := (unit.mass_eq v).trans hb
    unfold u Ritter.dilate
    rw [Cell.mass_mul,hz,mul_zero]
  have hs : energy u = size u := by
    rw [←A_energy,←B_size,Ritter.A_mul,Ritter.B_mul,←ea,←eb]
    field_simp
  have hx : impact u + 2*(threshold-η)*size u < 0 := by
    rw [triangle_eq hu,←B_size,Ritter.triangle_mul hk.le,Ritter.B_mul,←eb]
    have he : (b/a)^3 * triangle v + 2*(threshold-η)*((b/a)^2*b^2) =
        (b/a)^3 * (triangle v + 2*(threshold-η)*(a*b)) := by field_simp
    rw [he]
    apply mul_neg_of_pos_of_neg (pow_pos hk 3)
    change 2*(threshold-η)*(a*b) < -triangle v at hn
    linarith only [hn]
  let w := hu.1.mk u
  have he : u =ᵐ[μ] w := hu.1.ae_eq_mk
  have hw : Scaled w := ⟨hu.1.measurable_mk,MemLp.ae_eq he hu,(integral_congr_ae he).symm.trans hh,
    (energy_eq he).symm.trans (hs.trans (size_eq he))⟩
  rw [impact_eq he,size_eq he] at hx
  refine ⟨hc,(h w hw hx).pull hc ?_⟩
  filter_upwards [he] with t ht
  rw [←ht]
  unfold benchmark u Ritter.dilate
  rw [←ea,←eb]
  field_simp

end Impact.Bins

