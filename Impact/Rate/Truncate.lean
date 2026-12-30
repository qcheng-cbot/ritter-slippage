import Impact.Rate.Direction
/-! First approximate an unbounded finite-energy trading rate by bounded
measurable functions with the same block decomposition. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax
open Strict FiniteRate

def trim (v : ℝ → ℝ) (n : ℕ) (t : ℝ) := max (-(n:ℝ)) (min (n:ℝ) (v t))

variable {M : ℕ} {v : ℝ → ℝ}

theorem trim_nice (hv : Measurable v) (n : ℕ) : Nice (trim v n) := by
  refine ⟨n,(measurable_const.max (measurable_const.min hv)),fun t =>
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    (min_le_left _ _)⟩⟩

theorem trim_reduced (v : ℝ → ℝ) (n : ℕ) (t : ℝ) : Bins.Reduced (v t) (trim v n t) := by
  have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  rcases le_total 0 (v t) with h|h
  · exact Or.inl ⟨le_max_of_le_right (le_min hp h),max_le ((neg_nonpos.mpr hp).trans h)
      (min_le_right _ _)⟩
  exact Or.inr ⟨le_max_of_le_right (le_min (h.trans hp) le_rfl),
    max_le (neg_nonpos.mpr hp) ((min_le_right _ _).trans h)⟩

theorem trim_blocks (hv : Bins.Blocks v M) (n : ℕ) : Bins.Blocks (trim v n) M := by
  obtain ⟨S,b,hS,hm,hs⟩ := hv
  exact ⟨S,b,hS,hm,fun t ht u hu he => reduced_sign (hs _ ht _ hu he)
    (trim_reduced v n t) (trim_reduced v n u)⟩

theorem trim_dom (hv : Sq v) (hm : Measurable v) : Dominated v (trim v) (mag v) := by
  refine ⟨hv.abs,fun _ => nice_sq (trim_nice hm _),fun _ _ => (trim_reduced _ _ _).vol,?_⟩
  filter_upwards with t
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |v t|)] with n hn
  exact (show trim v n t = v t by rw [trim,min_eq_right (abs_le.mp hn).2,
    max_eq_right (abs_le.mp hn).1]).symm

theorem value_unchanged {w : ℝ → ℝ} (he : v =ᵐ[μ] w) (s : ℝ) :
    Strict.value v s = Strict.value w s := by
  change impact v+s*(Strict.energy v+Strict.size v) =
    impact w+s*(Strict.energy w+Strict.size w)
  rw [impact_eq he,FiniteRate.energy_eq he,size_eq he]

theorem zero_value (hn : v =ᵐ[μ] 0) (s : ℝ) : Strict.value v s = 0 := by
  rw [value_unchanged hn]
  simp [Strict.value,impact,form,integrand,expense,Cell.mass]

theorem value_interval (hv : Sq v) (s : ℝ) :
    Strict.value v s = triangle v+s*(Ritter.A v+Ritter.B v) := by
  rw [Strict.value,triangle_eq hv,A_energy,B_size]
  rfl

end Impact.Rate

