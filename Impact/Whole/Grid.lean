import Impact.Whole.Energy
import Impact.Gap.Bound
/-! The estimate for step inputs, tested against a second independent
step input. Neither field has a balance or sign restriction. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Gap
variable {ι : Type} [Fintype ι] (p : Grid ι) (x y : ι → ℝ)

theorem response_mat :
    (∑ i, x i * (p.cell i).mass (response p y)) = p.mat x y := by
  simp only [mass_response,Tiles.mat,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem diagonal :
    prodI (source p y) (response p y) = B * p.mat y y := by
  have hf := inverse p y
  rw [←response_mat,Finset.mul_sum,prodI,←p.sum_mass _ (Strict.mul_on unit hf.ig hf.cf)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [←(p.cell i).mass_mul,←(p.cell i).mass_mul]
  apply (p.cell i).mass_congr
  intro t ht
  rw [source_eq p y i ht];ring

theorem step_energy :
    (unit.mass fun t => response p y t ^ 2) ≤ 2 * p.mat y y := by
  have h := energy (inverse p y)
  rw [diagonal,prodI] at h
  apply le_of_mul_le_mul_left _ B_pos
  simpa only [sq,mul_left_comm B 2] using h

theorem point (f : ℝ → ℝ) (hf : Continuous f) (c : Cell) (a b : ℝ) :
    0 ≤ c.len*(a-b)^2 + 2*(a*c.mass f) + c.mass (fun t => f t^2) - 2*(b*c.mass f) := by
  have h := c.mass_nn (f:=fun t => (a-b+f t)^2) (fun _ _ => sq_nonneg _)
  have he : c.mass (fun t => (a-b+f t)^2) =
      c.mass (fun t => (a-b)^2 + (2*(a-b))*f t + f t^2) := by
    apply c.mass_congr;intro t _;ring
  rw [he,c.mass_add (by fun_prop) (by fun_prop),c.mass_add continuous_const
    (continuous_const.mul hf),c.mass_mul,c.mass_const] at h
  linarith only [h]

theorem step_test :
    0 ≤ (∑ i, (p.cell i).len*(x i-y i)^2) + 2*p.mat x y := by
  have hf := (inverse p y).cf
  have h := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => point _ hf (p.cell i) (x i) (y i))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    response_mat,p.sum_mass _ (unit.intg (hf.pow 2))] at h
  linarith only [h,step_energy p y]

end Impact.Whole

