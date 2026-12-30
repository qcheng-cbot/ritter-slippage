import Impact.Mixture
import Impact.Gap.Potential
import Impact.Normalize
/-!
Application of the centered inequality to the original balanced problem.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {σ c : ℝ}

theorem mass_response (r : Grid κ) (z : κ → ℝ) (u : Cell) :
    u.mass (response r z) = ∑ j, z j * W u (r.cell j) := by
  unfold response
  simp only [W_row,row]
  unfold Cell.mass
  rw [integral_finset_sum _ (fun i _ => u.intg (by fun_prop))]
  simp only [integral_const_mul]

theorem centering (r : Grid κ) (m : κ → Mix) (hm : r.Balanced m) (b : ℝ) :
    (∑ i, (m i).x * (r.cell i).mass (fun t => response r (fun j => (m j).z) t + b)) =
      r.J m := by
  simp only [Cell.mass_add _ (inverse _ _).cf continuous_const,mass_response,Cell.mass_const,
    mul_add,Finset.sum_add_distrib]
  have hh : ∑ i, (m i).x*((r.cell i).len*b) = 0 := by
    simp only [← mul_assoc,←Finset.sum_mul]
    conv_lhs => lhs;arg 2;ext;rw [mul_comm]
    rw [show (∑ i, (r.cell i).len * (m i).x) = 0 from hm,zero_mul]
  rw [hh,add_zero]
  unfold Tiles.J Tiles.mat
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Impact.Gap
