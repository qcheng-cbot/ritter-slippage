import Impact.Bins.Reduce
/-! Bounded clusters of arbitrary normalized almost maximizers realize
the cutoff. Control of the lost volume holds simultaneously on all cells. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

def lost (v w : ℝ → ℝ) (t : ℝ) := |v t|-|w t|

variable {v w : ℝ → ℝ} {u x : ℕ → ℝ → ℝ}

theorem Pair.ig (h : Pair v w) : Integrable (lost v w) μ :=
  (integr h.raw.sq).abs.sub' h.bounded.ig.abs

theorem Pair.vol (h : Pair v w) :
    0 ≤ unit.mass (lost v w) ∧ unit.mass (lost v w) ≤ expense v-expense w := by
  have he : energy w ≤ energy v :=
    integral_mono (h.bounded.power 2).ig h.raw.sq.integrable_sq
      (fun t => sq_le_sq.mpr (h.shrunk t).vol)
  refine ⟨unit.mass_nn fun t _ => sub_nonneg.mpr (h.shrunk t).vol,?_⟩
  have hk : unit.mass (lost v w) = size v-size w :=
    integral_sub (integr h.raw.sq).abs h.bounded.ig.abs
  rw [hk]
  change size v-size w ≤ energy v+size v-(energy w+size w)
  linarith only [he]

theorem Pair.cost (h : Pair v w) : 0 ≤ value w threshold ∧
    value w threshold + 1/250*unit.mass (lost v w) ≤ value v threshold := by
  have hp : 0 < value w threshold :=
    Choice.ordinary_strict ⟨_,h.bounded⟩ h.bal (by linarith only [h.floor])
  refine ⟨hp.le,?_⟩
  have hf := h.fall
  have hm : 1/250 ≤ threshold-1/50 := by linarith only [Witness.lower]
  have hx := mul_le_mul hm h.vol.2 h.vol.1 (by linarith only [hm] : 0 ≤ threshold-1/50)
  unfold value at hf ⊢
  linarith only [hf,hx]

structure End (u x : ℕ → ℝ → ℝ) (m : ℝ → Mix) (E : ℝ → ℝ) : Prop where
  pair : ∀ n, Pair (u n) (x n)
  cl : Cluster x m E
  volume : 1/4000 ≤ B m
  zero : I m+threshold*(A m+B m)=0
  loss : Tendsto (fun n => unit.mass (lost (u n) (x n))) tailFilter (𝓝 0)

theorem settle (h : ∀ n, Pair (u n) (x n))
    (ht : Tendsto (fun n => value (u n) threshold) atTop (𝓝 0)) :
    ∃ m E, End u x m E := by
  have h1 : Tendsto (fun n => value (x n) threshold) atTop (𝓝 0) :=
    squeeze_zero (fun n => (h n).cost.1)
      (fun n => by linarith only [(h n).cost.2,(h n).vol.1]) ht
  have h2 : Tendsto (fun n => unit.mass (lost (u n) (x n))) atTop (𝓝 0) :=
    squeeze_zero (fun n => (h n).vol.1)
      (fun n => by linarith only [(h n).cost.1,(h n).cost.2])
      (show Tendsto (fun n => 250*value (u n) threshold) atTop (𝓝 0) by
        simpa using ht.const_mul 250)
  have hx (n : ℕ) := (h n).bounded
  obtain ⟨m,E,H⟩ := cluster_fields hx (fun n => (h n).bal)
  have hB := H.size.mass (c:=unit) Subset.rfl
  have hb : 1/4000 ≤ B m := ge_of_tendsto' hB (fun n => (h n).floor)
  have hz (n : ℕ) : Field capRoot (fun t => root (x n t)) := by
    refine ⟨root_cont.measurable.comp (hx n).meas,fun t => ?_⟩
    rw [← Real.sqrt_sq_eq_abs,root_sq]
    exact Real.sqrt_le_sqrt ((hx n).bound t)
  have hi := H.rate.product H.signal H.legal.x H.legal.z hx hz
  have ha := H.squareCost.mass (c:=unit) Subset.rfl
  have he : I m + threshold*(unit.mass E + B m) = 0 :=
    tendsto_nhds_unique (hi.add ((ha.add hB).const_mul threshold)) (h1.mono_left (Ultrafilter.of_le _))
  have hc : A m ≤ unit.mass E := integral_mono_ae H.legal.a.ig H.squareCost.ig H.lower
  have hu : I m + threshold*(A m + B m) ≤ 0 := by
    linarith only [he,mul_le_mul_of_nonneg_left hc threshold_nn]
  exact ⟨m,E,h,H,hb,hu.antisymm H.legal.safe,h2.mono_left (Ultrafilter.of_le _)⟩

end Impact.Bins
