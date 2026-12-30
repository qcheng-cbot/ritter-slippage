import Impact.Whole.Ordinary
import Impact.Relax.Maximum
/-! Reduce an arbitrary sequence of nearly optimal ordinary rates to a
uniformly bounded one. The discarded absolute volume is controlled
by the gap in cost at the exact cutoff. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

variable {v w : ℝ → ℝ} {x y r : ℝ}

def Reduced (x y : ℝ) : Prop := 0 ≤ y ∧ y ≤ x ∨ x ≤ y ∧ y ≤ 0

theorem Reduced.flip (h : Reduced x y) : Reduced (-x) (-y) := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inr ⟨neg_le_neg h',neg_nonpos.mpr h⟩
  exact Or.inl ⟨neg_nonneg.mpr h',neg_le_neg h⟩

theorem Reduced.vol (h : Reduced x y) : |y| ≤ |x| := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · exact (abs_of_nonneg h).trans_le (h'.trans (le_abs_self _))
  rw [abs_of_nonpos h']
  exact (neg_le_neg h).trans (neg_le_abs _)

theorem clip_reduced (hr : 0 ≤ r) (x : ℝ) : Reduced x (clip r x) := by
  rcases le_total 0 x with hx|hx
  · exact Or.inl ⟨le_max_of_le_right (le_min hr hx),
      max_le (by linarith) (min_le_right _ _)⟩
  exact Or.inr ⟨le_max_of_le_right (le_min (hx.trans hr) le_rfl),
    max_le (by norm_num) ((min_le_right _ _).trans hx)⟩

theorem floor_vol (h : Scaled v) (hs : size v/25 < -impact v) :
    1/2000 < size v := by
  by_contra! he
  let z := fun t => root (v t)
  have hz := forward h.sq (signed h.sq)
  have hp : unit.mass (fun t => -(v t*past z t)) ≤ unit.mass (fun t => 1/25*|v t|) := by
    apply setIntegral_mono_on hz.1.neg ((integr h.sq).abs.const_mul _) unit.meas
    intro t ht
    have hh : |past z t| ≤ 1/25 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [sq_abs]
      exact (past_bound_sq h.sq ht).trans (by linarith only [he])
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have ht : unit.mass (fun t => -(v t*past z t)) = -impact v := by
    rw [impact,hz.2]
    exact integral_neg _
  rw [ht,Cell.mass_mul] at hp
  unfold size at *
  linarith only [hp,hs]

structure Pair (v w : ℝ → ℝ) : Prop where
  raw : Scaled v
  large : 1/2000 < size v
  bounded : Field 512 w
  bal : unit.mass w = 0
  floor : 1/4000 ≤ size w
  shrunk : ∀ t, Reduced (v t) (w t)
  fall : value w (1/50) ≤ value v (1/50)

theorem reduce (h : Scaled v) (hd : 1/2000 < size v) :
    ∃ w, Pair v w := by
  have hh {x} (h : Scaled x) (he : 0 ≤ unit.mass (cut x 512))
      (hs : 1/2000 < size x) : ∃ w, Pair x w := by
    obtain ⟨r,hr,hb⟩ := h.balance he
    have hn : 0 ≤ r := by linarith only [hr.1,hs]
    have ht := h.kept hn hr.2 hb
    exact ⟨_,h,hs,⟨(within h.meas hr.2).meas,fun t => clip_limit hr.2 _⟩,hb,by linarith only [ht,hs],
      fun t => clip_reduced hn _,h.cheaper le_rfl hr.1 hr.2 hb⟩
  rcases le_total 0 (unit.mass (cut v 512)) with he|he
  · exact hh h he hd
  obtain ⟨u,hu⟩ := hh h.neg (by rw [Relax.reflect];exact neg_nonneg.mpr he)
    (by simpa only [size,Pi.neg_apply,abs_neg] using hd)
  refine ⟨-u,h,hd,⟨hu.bounded.meas.neg,?_⟩,Choice.mass_neg _ hu.bal,?_,?_,?_⟩
  · intro t;rw [Pi.neg_apply,abs_neg];exact hu.bounded.bound _
  · simpa only [size,Pi.neg_apply,abs_neg] using hu.floor
  · intro t;simpa only [Pi.neg_apply,neg_neg] using (hu.shrunk t).flip
  rw [neg_value,←neg_value v]
  exact hu.fall

end Impact.Bins
