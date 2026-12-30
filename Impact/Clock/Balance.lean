import Impact.Clock.Stationary
/-! A one-parameter integral identity. The right side differentiates to
the contribution of trade pairs straddling the cut. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

variable {m : ℝ → Mix} {M c : ℝ}

def torque (m : ℝ → Mix) (c : ℝ) := ∫ p, portion c p*raw m p ∂rect unit unit

theorem torque_ig (hm : Schedule M m) (c : ℝ) :
    Integrable (fun p => portion c p*raw m p) (rect unit unit) := by
  apply (hm.x.ig_form hm.z _ _).bdd_mul (portion_meas c).aestronglyMeasurable
  exact ⟨1, fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (portion_mem c p).1]
                        exact (portion_mem c p).2⟩

theorem front_abs (c t : ℝ) : |front c t| ≤ 1 := by
  rw [abs_of_nonneg (front_mem c t).1];exact (front_mem c t).2

theorem balance (hm : Schedule M m) (hz : I m + threshold*(A m+B m) = 0)
    (hab : A m = B m) (hc : c ∈ Icc (0:ℝ) 1) :
    4*(∫ t, front c t*load m t ∂μ) = torque m c + 3*c*I m := by
  have hi := stationary hm hz hc
  obtain ⟨hi1,hi2,hi3⟩ := dual hm (front_meas c) (front_abs c)
  have hj : Integrable (raw m) (rect unit unit) := hm.x.ig_form hm.z _ _
  have hk : Integrable (fun t => front c t * square m t) μ :=
    hm.a.ig.bdd_mul (front_meas c).aestronglyMeasurable
      ⟨1,fun t => (Real.norm_eq_abs _).trans_le (front_abs _ _)⟩
  have h1 : changeI m c = fun p =>
      qweight m (front c) p / 2 - (portion c p*raw m p) / 4 - c/4*raw m p := by
    ext;unfold changeI qweight; ring
  have h2 : changeA m c = fun t => c*square m t - front c t * square m t := by
    ext;unfold changeA;ring
  have h3 : (fun t => front c t*load m t) =
      fun t => (front c t*(Z m t*future (X m) t)) / 2 - threshold*(front c t*square m t) := by
    ext;unfold load;ring
  have hl := (torque_ig hm c).div_const (4:ℝ)
  rw [h1,h2,integral_sub ((hi1.div_const 2).sub' hl) (hj.const_mul (c/4)),
    integral_sub (hi1.div_const 2) hl,integral_div,integral_div,hi3,integral_const_mul,
    integral_sub (hm.a.ig.const_mul _) hk,integral_const_mul] at hi
  rw [h3,integral_sub (hi2.div_const 2) (hk.const_mul _),integral_div,integral_const_mul]
  have h0 : I m = -(2*threshold*A m) := by rw [←hab] at hz;linarith
  change _ - c/4*I m + threshold*(c*A m-_) = 0 at hi
  unfold torque
  linarith only [hi,congrArg (fun t => c*t) h0]

end Impact.Clock
