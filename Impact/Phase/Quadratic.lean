import Impact.Phase.Iterate
/-! Absorb the cutoff error by positivity of the quadratic form, keeping
a full second power of the shift. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

def coupled (b f : ℝ → ℝ) := unit.mass (fun t => b t * Moving.even f t)
variable {b f : ℝ → ℝ} {C : ℝ}

theorem coupled_eq (hb : Nice b) (hf : Nice f) :
    Integrable (fun t => b t * Moving.even f t) μ ∧
    coupled b f = ∫ p, both p * (b p.1*f p.2) ∂pairs := by
  have he (t) : (∫ u, both (t,u)*(b t*f u) ∂μ) = b t*Moving.even f t := by
    rw [Moving.even,←integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hi := ig_pair hb hf
  constructor
  · simpa only [he] using hi.integral_prod_left
  · rw [integral_prod _ hi]
    simp only [he];rfl

theorem symmetry (hb : Nice b) (hf : Nice f) : coupled f b = coupled b f := by
  rw [(coupled_eq hf hb).2,(coupled_eq hb hf).2,integral_prod_symm _ (ig_pair hf hb),
    integral_prod _ (ig_pair hb hf)]
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with t
  simp only [both,Prod.swap_prod_mk];ring

theorem absorb (hb : Held b) (hf : Nice f) :
    energy f ≤ 2*coupled b f + energy (fun t => f t-b t) := by
  have he : energy (fun t => f t-b t) = energy f + energy b - (coupled b f+coupled f b) := by
    rw [(coupled_eq hf hb.nice).2,(coupled_eq hb.nice hf).2,energy,energy,energy,
      ←integral_add (ig_pair hf hf) (ig_pair hb.nice hb.nice),
      ←integral_add (ig_pair hb.nice hf) (ig_pair hf hb.nice)]
    erw [←integral_sub ((ig_pair hf hf).add (ig_pair hb.nice hb.nice))
      ((ig_pair hb.nice hf).add (ig_pair hf hb.nice))]
    apply integral_congr_ae
    filter_upwards with p
    simp only [Pi.add_apply];ring
  rw [symmetry hb.nice hf] at he
  linarith only [he,hb.energy_nn]

theorem quadratic (hf : Relax.Field C f) : energy f ≤ 8/3*C^2 := by
  have hi : Nice f := ⟨_,hf⟩
  obtain ⟨he,hu⟩ := even_L1 hi
  obtain ⟨hx,hy⟩ := energy_eq hi
  have ht : unit.mass (fun t => |f t|) ≤ C := by
    apply (integral_mono hf.ig.abs (Nice.const _).ig hf.bound).trans_eq
    exact (unit.mass_const _).trans (by rw [unit_len];ring)
  rw [hy]
  trans unit.mass (fun t => C*|Moving.even f t|)
  · apply integral_mono hx (he.abs.const_mul _)
    intro t
    refine (le_abs_self _).trans ?_
    rw [abs_mul];exact mul_le_mul_of_nonneg_right (hf.bound _) (abs_nonneg _)
  rw [Cell.mass_mul]
  have hp := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 8/3))) hf.nn
  linarith only [hp]

end Impact.Phase

