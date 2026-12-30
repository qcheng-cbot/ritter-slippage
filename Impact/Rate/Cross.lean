import Impact.Rate.Delay
/-! On opposite sides of a cut the absolute kernel error has mass O(h),
despite the singularity. Integrate first in the earlier time. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {f g : ℝ → ℝ} {h c t C D : ℝ}

theorem strip (hc : c ∈ unit.dom) (hh : 0 ≤ h) (ht : c < t) :
    (∫ u in Ioc 0 c, G (t-u)-G (t-u+h)) ≤ h*G (t-c) := by
  let d : Cell := ⟨0,c,hc.1⟩
  have he (u : ℝ) : t-u+h=t+h-u := by ring
  simp only [he]
  change d.mass (fun u => G (t-u)-G (t+h-u)) ≤ _
  have hs : d.mass (fun u => G (t-u)-G (t+h-u)) =
      d.mass (fun u => G (t-u)) - d.mass (fun u => G (t+h-u)) :=
    integral_sub (G_intL d _) (G_intL d _)
  rw [hs,row,row]
  have hx := sub_pos.mpr ht
  have hb := F_far hx le_rfl (show t-c ≤ t+h-c by linarith)
  dsimp only [d]
  linarith only [hb,F_mono (show t-0 ≤ t+h-0 by linarith)]

theorem cross_row (hf : Relax.Field C f) (hg : Relax.Field D g)
    (hc : c ∈ unit.dom) (hh : 0 ≤ h) (t : ℝ) :
    (∫ u, flow h (late c f) (early c g) (t,u) -
      flow 0 (late c f) (early c g) (t,u) ∂μ) ≤ C*D*(h*G (t-c)) := by
  have hcd := mul_nonneg hf.nn hg.nn
  by_cases ht : c < t
  · let R := fun u => (G (t-u+h)-G (t-u))*(f t*g u)
    have he : (fun u => flow h (late c f) (early c g) (t,u) -
        flow 0 (late c f) (early c g) (t,u)) = (Iic c).indicator R := by
      ext u
      simp only [flow,ret,late,early,indicator,mem_Ioi,mem_Iic,if_pos ht,R,add_zero]
      split <;> ring
    rw [he,μ,setIntegral_indicator measurableSet_Iic]
    have hc' : unit.dom ∩ Iic c = Ioc 0 c := by
      change Ioc (0:ℝ) 1 ∩ Iic c = _
      rw [Ioc_inter_Iic,inf_eq_right.mpr (show c ≤ 1 from hc.2)]
    rw [hc']
    let d : Cell := ⟨0,c,hc.1⟩
    have he' (u : ℝ) : t-u+h=t+h-u := by ring
    have h1 : IntegrableOn (fun u => G (t-u+h)) (Ioc 0 c) := by
      simp only [he']
      exact G_intL d _
    have h2 : IntegrableOn (fun u => G (t-u)) (Ioc 0 c) := G_intL d _
    have hi : IntegrableOn R (Ioc 0 c) :=
      mult_ig (h1.sub h2) ((Nice.const (f t)).mul ⟨_,hg⟩)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (strip hc hh ht) hcd)
    rw [←integral_const_mul]
    apply setIntegral_mono_on hi ((h2.sub h1).const_mul _) measurableSet_Ioc
    intro u hu
    have hn := G_anti (show 0 < t-u by linarith [hu.2]) (show t-u ≤ t-u+h by linarith)
    apply (le_abs_self _).trans
    unfold R
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hn),neg_sub,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hf.bound _) (hg.bound _) (abs_nonneg _) hf.nn)
      (sub_nonneg.mpr hn)
  simp only [flow,late,indicator,mem_Ioi,if_neg ht,zero_mul,mul_zero,sub_zero,integral_zero]
  exact mul_nonneg hcd (mul_nonneg hh (G_nn _))

theorem cross_bound (hf : Relax.Field C f) (hg : Relax.Field D g)
    (hc : c ∈ unit.dom) (hh : 0 ≤ h) :
    skew h (late c f) (early c g) - skew 0 (late c f) (early c g) ≤ C*D*(h*(4/3)) := by
  have hi (r : ℝ) : Integrable (flow r (late c f) (early c g)) pairs :=
    flow_ig ((show Nice f from ⟨_,hf⟩).ind (measurableSet_Ioi (a:=c)))
    ((show Nice g from ⟨_,hg⟩).ind (measurableSet_Iic (a:=c))) r
  have ht : Integrable (fun p => flow h (late c f) (early c g) p -
      flow 0 (late c f) (early c g) p) pairs := (hi h).sub (hi 0)
  unfold skew
  rw [←integral_sub (hi h) (hi 0),integral_prod _ ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (unit_col_le hc) hh) (mul_nonneg hf.nn hg.nn))
  rw [←Cell.mass_mul,←Cell.mass_mul]
  exact integral_mono ht.integral_prod_left (((G_intR unit c).const_mul h).const_mul _)
    (cross_row hf hg hc hh)

end Impact.Rate

