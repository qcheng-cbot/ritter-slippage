import Impact.Finite.Sharp
/-! Equality cases and the no-manipulation criterion in the enlarged domain. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.FiniteRate
open Strict Relax

variable {v : ℝ → ℝ}

theorem zero_case (hv : Sq v) (hn : v =ᵐ[μ] 0) :
    triangle v = 0 ∧ Ritter.A v = 0 ∧ Ritter.B v = 0 := by
  rw [←triangle_eq hv,impact_eq hn,A_energy,energy_eq hn,B_size,size_eq hn]
  simp [impact,form,integrand,energy,size,Cell.mass]

def trips (v : ℝ → ℝ) := Sq v ∧ (∫ t in (0:ℝ)..1, v t) = 0

def quotients : Set ℝ := {q | ∃ v, trips v ∧ ¬v =ᵐ[μ] 0 ∧
  q = -triangle v / (Real.sqrt (Ritter.A v)*Real.sqrt (Ritter.B v))}

theorem strict_upper {q : ℝ} (hq : q ∈ quotients) : q < 2*threshold := by
  obtain ⟨v,⟨hv,hb⟩,hn,rfl⟩ := hq
  obtain ⟨ha,he⟩ := nonzero hv hn
  rw [←A_energy] at ha;rw [←B_size] at he
  exact (div_lt_iff₀ (mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr he))).mpr
    (sharp hv hb hn)

theorem supremum : IsLUB quotients (2*threshold) := by
  refine ⟨fun _ h => (strict_upper h).le,fun b hb => Ritter.xi_lub.2 ?_⟩
  rintro _ ⟨v,hv,hn,rfl⟩
  have he := of_cont hv.1
  apply hb
  refine ⟨v,⟨he,hv.2⟩,?_,rfl⟩
  intro ha
  exact (Ritter.pos hv hn).1.ne' (zero_case he ha).2.1

theorem product {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    (∀ v, trips v → 0 ≤ triangle v + η*Ritter.A v + σ*Ritter.B v) ↔ threshold^2 ≤ η*σ := by
  constructor
  · intro h
    exact (Ritter.product_criterion hη hσ).mp (fun v hv => h v ⟨of_cont hv.1,hv.2⟩)
  intro hs v hv
  by_cases hn : v =ᵐ[μ] 0
  · obtain ⟨hi,ha,hb⟩ := zero_case hv.1 hn
    rw [hi,ha,hb];norm_num
  exact (unequal hη hσ hs hv.1 hv.2 hn).le

theorem safe {s : ℝ} (hs : threshold ≤ s) (hv : trips v) :
    0 ≤ triangle v + s*(Ritter.A v+Ritter.B v) := by
  by_cases hn : v =ᵐ[μ] 0
  · obtain ⟨hi,ha,hb⟩ := zero_case hv.1 hn
    rw [hi,ha,hb];norm_num
  exact (strict hs hv.1 hv.2 hn).le

end Impact.FiniteRate
