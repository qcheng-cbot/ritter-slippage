import Impact.Weave.Uniform
/-! Represent each increment as the integral of a signed density with controlled mass. -/
noncomputable section
namespace Impact.Weave
open Strict Mesh Phase Relax Set MeasureTheory
variable {f g : ℝ → ℝ} {M N a b : ℝ} {ι : Type} [Fintype ι]

def Density (f : ℝ → ℝ) (M : ℝ) :=
  ∃ g : ℝ → ℝ, IntegrableOn g unit.dom ∧ unit.mass (fun t => |g t|) ≤ M ∧
    ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → t ≤ 1 → f t - f s = ∫ u in Ioc s t, g u

theorem Density.weaken (hf : Density f M) (h : M ≤ N) : Density f N := by
  obtain ⟨u,hi,hu,he⟩ := hf
  exact ⟨u,hi,hu.trans h,he⟩

theorem Density.plus (hf : Density f M) (hg : Density g N) :
    Density (fun t => f t+g t) (M+N) := by
  obtain ⟨u,hi,hu,he⟩ := hf
  obtain ⟨v,hj,hv,ha⟩ := hg
  refine ⟨fun t => u t + v t,hi.add hj,?_,?_⟩
  · apply le_trans _ (add_le_add hu hv)
    rw [Cell.mass,Cell.mass,Cell.mass,← integral_add hi.abs hj.abs]
    exact integral_mono (hi.add hj).abs (hi.abs.add hj.abs) fun _ => abs_add_le _ _
  · intro s t hs hst ht
    have hc : Ioc s t ⊆ unit.dom := Ioc_subset_Ioc hs ht
    rw [integral_add (hi.mono_set hc) (hj.mono_set hc),←he hs hst ht,←ha hs hst ht]
    ring

theorem Density.smul (hf : Density f M) (k : ℝ) :
    Density (fun t => k*f t) (|k| * M) := by
  obtain ⟨u,hi,hu,he⟩ := hf
  refine ⟨fun t => k*u t,hi.const_mul k,?_,?_⟩
  · simp only [abs_mul,Cell.mass_mul]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  · intro s t hs hst ht
    rw [integral_const_mul,←he hs hst ht,mul_sub]

theorem Density.minus (hf : Density f M) (hg : Density g N) :
    Density (fun t => f t-g t) (M+N) := by
  simpa only [neg_one_mul,abs_neg,abs_one,one_mul,←sub_eq_add_neg] using hf.plus (hg.smul (-1))

theorem Density.zero : Density (fun _ => 0) 0 := by
  exact ⟨fun _ => 0, integrable_zero _ _ _,by simp [Cell.mass],by simp⟩

theorem Density.sum {α : Type} (S : Finset α) (u : α → ℝ → ℝ) (d : α → ℝ)
    (hf : ∀ i ∈ S, Density (u i) (d i)) :
    Density (fun t => ∑ i ∈ S, u i t) (∑ i ∈ S, d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Density.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).plus
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

def pulse (a b t : ℝ) := F (t-a) - F (t-b)
def mirrorPulse (a b t : ℝ) := F (b-t) - F (a-t)

theorem pulse_dev (a b : ℝ) : Density (pulse a b) (3*rad (b-a)) := by
  refine ⟨fun t => G (t-a)-G (t-b),(G_intR unit a).sub (G_intR unit b),
    by rw [rad_swap];exact outside unit a b,?_⟩
  intro s t hs hst ht
  have hc : Ioc s t ⊆ unit.dom := Ioc_subset_Ioc hs ht
  rw [integral_sub ((G_intR unit a).mono_set hc) ((G_intR unit b).mono_set hc),
    ← intervalIntegral.integral_of_le hst,← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_sub_right,
    G_int,G_int,pulse,pulse]
  ring

theorem mirror_dev (a b : ℝ) : Density (mirrorPulse a b) (3*rad (b-a)) := by
  refine ⟨fun t => G (a-t)-G (b-t),(G_intL unit a).sub (G_intL unit b),
    by rw [rad_swap];exact outside' unit a b,?_⟩
  intro s t hs hst ht
  have hc : Ioc s t ⊆ unit.dom := Ioc_subset_Ioc hs ht
  rw [integral_sub ((G_intL unit a).mono_set hc) ((G_intL unit b).mono_set hc),
    ← intervalIntegral.integral_of_le hst,← intervalIntegral.integral_of_le hst,
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_sub_left,
    G_int,G_int,mirrorPulse,mirrorPulse]
  ring

end Impact.Weave
