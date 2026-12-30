import Impact.Choice.Ordinary
/-! Absolute integrability and Fubini on the full finite-energy domain.
Both the kernel and the separated product are square integrable. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.FiniteRate
open Strict Relax

abbrev Sq (v : ℝ → ℝ) := MemLp v 2 μ
variable {x z v f g : ℝ → ℝ}

theorem integr (hv : Sq v) : Integrable v μ := hv.integrable (by norm_num)

theorem signed (hv : Sq v) : Sq (fun t => root (v t)) := by
  apply (memLp_two_iff_integrable_sq (root_cont.comp_aestronglyMeasurable hv.1)).mpr
  simp only [root_sq];exact (integr hv).abs

theorem past_k (t : ℝ) : Sq (fun u => G (t-u)) :=
  (memLp_two_iff_integrable_sq (G_intL unit t).aestronglyMeasurable).mpr (G2_intL t)

theorem future_k (t : ℝ) : Sq (fun u => G (u-t)) :=
  (memLp_two_iff_integrable_sq (G_intR unit t).aestronglyMeasurable).mpr (G2_intR t)

theorem kernel : MemLp kern 2 (rect unit unit) := by
  apply (memLp_two_iff_integrable_sq kern_meas.aestronglyMeasurable).mpr
  apply (integrable_prod_iff (kern_meas.pow_const (2:ℕ)).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun t => G2_intL t),?_⟩
  have he (t : ℝ) : (∫ u in unit.dom, ‖kern (t,u)^2‖) = F2 t - F2 (t-1) := by
    simp only [Real.norm_eq_abs,abs_pow,sq_abs]
    exact row2 t
  simp only [he]
  exact unit.intg (by unfold F2;fun_prop)

theorem prod_L2 (hx : Sq x) (hz : Sq z) :
    MemLp (fun p : ℝ × ℝ => x p.1*z p.2) 2 (rect unit unit) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => x p.1*z p.2) (rect unit unit) :=
    (hx.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hz.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [mul_pow]
  exact hx.integrable_sq.mul_prod hz.integrable_sq

theorem absolute (hx : Sq x) (hz : Sq z) :
    Integrable (integrand x z) (rect unit unit) := kernel.integrable_mul (prod_L2 hx hz)

theorem forward (hx : Sq x) (hz : Sq z) :
    Integrable (fun t => x t*past z t) μ ∧
    form unit unit x z = unit.mass (fun t => x t*past z t) := by
  have he (t : ℝ) : (∫ u in unit.dom, integrand x z (t,u)) = x t*past z t := by
    unfold past Cell.mass
    rw [←integral_const_mul]
    exact setIntegral_congr_fun unit.meas (fun u _ => by unfold integrand kern;ring)
  have hi := absolute hx hz
  constructor
  · simpa only [he] using hi.integral_prod_left
  rw [form,integral_prod _ hi];simp only [he];rfl

theorem backward (hx : Sq x) (hz : Sq z) :
    Integrable (fun t => z t*future x t) μ ∧
    form unit unit x z = unit.mass (fun t => z t*future x t) := by
  have he (t : ℝ) : (∫ u in unit.dom, integrand x z (u,t)) = z t*future x t := by
    unfold future Cell.mass
    rw [←integral_const_mul]
    exact setIntegral_congr_fun unit.meas (fun u _ => by unfold integrand kern;ring)
  have hi := absolute hx hz
  constructor
  · simpa only [he] using hi.integral_prod_right
  rw [form,integral_prod_symm _ hi];simp only [he];rfl

theorem schwarz (hf : Sq f) (hg : Sq g) :
    (unit.mass (fun t => f t*g t))^2 ≤ energy f * energy g := by
  apply Gap.quadratic (energy_nn g) (energy_nn f)
  intro a
  have hi : Integrable (fun t => f t*g t) μ := hf.integrable_mul hg
  unfold energy
  rw [←Cell.mass_mul,←Cell.mass_mul]
  unfold Cell.mass
  rw [←integral_sub (hi.const_mul _) (hg.integrable_sq.const_mul _)]
  apply integral_mono ((hi.const_mul _).sub (hg.integrable_sq.const_mul _)) hf.integrable_sq
  intro t
  simp only [Pi.sub_apply]
  linarith only [sq_nonneg (a*g t-f t)]

end Impact.FiniteRate
