import Impact.Whole.Passage
import Impact.Clock.Price
/-! Variance bound for the influence of future trades, and the
quadratic inequality for the adjoint integral. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Choice Strict Relax

variable {x q v : ℝ → ℝ} {t : ℝ}

theorem sq (hx : Nice x) : FiniteRate.Sq x :=
  (memLp_two_iff_integrable_sq hx.meas.aestronglyMeasurable).mpr (hx.power 2).ig

theorem adjoint (hx : Nice x) (hv : Nice v) (he : EqOn q (future x) unit.dom) :
    form unit unit x v = Gap.prodI v q := by
  rw [(FiniteRate.backward (sq hx) (sq hv)).2]
  exact unit.mass_congr fun _ ht => by rw [he ht]

theorem dissipation (hx : Nice x) (hq : Nice q) (he : EqOn q (future x) unit.dom) :
    Strict.energy q ≤ 2 * Gap.prodI x q := by
  have hh := contract hx (hx.sub hq)
  rw [adjoint hx (hx.sub hq) he] at hh
  have h1 : Gap.prodI (fun t => x t-q t) q = Gap.prodI x q - Strict.energy q := by
    unfold Gap.prodI Strict.energy
    simp only [sub_mul, pow_two]
    exact integral_sub (hx.mul hq).ig (hq.mul hq).ig
  simp only [sub_sub_cancel,h1] at hh
  unfold Strict.energy
  unfold Strict.energy at hh
  linarith only [hh]

theorem cubic {d : ℝ} (hd : 0 ≤ d) : F2 d - F d^2 ≤ Real.sqrt (2/3) := by
  let a := Real.sqrt (3/8)
  let x := Real.sqrt d
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have ha2 : a^2 = 3/8 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt (2/3) = 4/3*a := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by unfold a; positivity : (0:ℝ)<4/3*a)).mpr
    linarith only [ha2]
  have hf : F d^2 = 16/9*x^3 := by
    unfold F x
    rw [posPow_of_nonneg _ hd,Real.sqrt_eq_rpow,mul_pow,←Real.rpow_mul_natCast hd,
      ←Real.rpow_mul_natCast hd]
    norm_num
  rw [hs,hf,F2]
  have hb : 0 ≤ (x-a)^2*(x+2*a) := by positivity
  change 2*x - _ ≤ _
  linarith only [hb,congrArg (fun z => z*a) ha2,congrArg (fun z => z*x) ha2]

theorem variance (ht : t ∈ Icc (0:ℝ) 1) :
    Strict.energy (fun u => G (u-t)-F (1-t)) ≤ Real.sqrt (2/3) := by
  have hi := G_intR unit t
  have hj := G2_intR t
  have he : unit.mass (fun u => G (u-t)) = F (1-t) := by
    rw [col,show unit.b=1 from rfl,show unit.a=0 from rfl,F_zero (sub_nonpos.mpr ht.1),sub_zero]
  let r := F (1-t)
  have hv : Strict.energy (fun u => G (u-t)-r) =
      unit.mass (fun u => G2 (u-t) - 2*r*G (u-t) + r^2) := by
    apply unit.mass_congr;intro u _;unfold G2;ring
  have hi' : unit.mass (fun u => G2 (u-t) - 2*r*G (u-t) + r^2) =
      unit.mass (fun u => G2 (u-t)) - unit.mass (fun u => 2*r*G (u-t)) +
        unit.mass (fun _ => r^2) := by
    unfold Cell.mass
    rw [←integral_sub hj (hi.const_mul (2*r))]
    exact integral_add (hj.sub (hi.const_mul (2*r))) (unit.intg continuous_const)
  rw [hv,hi',col2,F2_zero (sub_nonpos.mpr ht.1),Cell.mass_mul,he,Cell.mass_const,unit_len]
  unfold r
  linarith only [cubic (sub_nonneg.mpr ht.2)]

theorem projected_l2 (hx : FiniteRate.Sq x) (hz : unit.mass x=0) (ht : t ∈ Icc (0:ℝ) 1) :
    future x t ^ 2 ≤ Real.sqrt (2/3) * Strict.energy x := by
  have hj : FiniteRate.Sq (fun _ => F (1-t)) := sq (Nice.const _)
  have hs : FiniteRate.Sq (fun u => G (u-t)-F (1-t)) := (FiniteRate.future_k t).sub hj
  have he : unit.mass (fun u => (G (u-t)-F (1-t))*x u) = future x t := by
    simp only [sub_mul]
    refine (integral_sub ((FiniteRate.future_k t).integrable_mul hx) ((FiniteRate.integr hx).const_mul (F (1-t)))).trans ?_
    rw [integral_const_mul,show (∫ u, x u ∂μ) = 0 from hz,mul_zero,sub_zero]
    rfl
  rw [←he]
  exact (FiniteRate.schwarz hs hx).trans
    (mul_le_mul_of_nonneg_right (variance ht) (energy_nn _))

theorem projected_bound (hx : Nice x) (hz : unit.mass x=0) (ht : t ∈ Icc (0:ℝ) 1) :
    future x t ^ 2 ≤ Real.sqrt (2/3) * Strict.energy x := projected_l2 (sq hx) hz ht

end Impact.Whole

