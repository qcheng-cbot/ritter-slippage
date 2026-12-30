import Impact.Choice.Price
import Impact.Variation
/-! Pointwise optimality. The constant multiplier incorporates the
constraint on total volume. A single exceptional set works for all roots. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

open Strict

def H (y q r : ℝ) := r * |r| * y + r*q + threshold * (r^4+r^2)

def price (y q : ℝ) (w : Mix) := w.x*y + w.z*q + threshold * w.cost

theorem single_H (y q r : ℝ) : price y q (single r) = H y q r := by
  obtain ⟨ha,hb,hc⟩ := single_fields r
  rw [price,ha,hb,hc,H]

namespace Plan

def first (m : Plan) (L : ℝ) (t : ℝ) := past m.z t + L
def last (m : Plan) := future m.x

def bill (m : Plan) (L : ℝ) (v : Plan) (t : ℝ) :=
  v.x t * first m L t + v.z t * last m t + threshold * v.c t

theorem integrated (m : Plan) (L : ℝ) (v : Plan) :
    Integrable (bill m L v) μ ∧ unit.mass (bill m L v) = drift m v + L*v.vol := by
  have hx (t : ℝ) :
      v.x t * past m.z t = ∫ u in unit.dom, integrand v.x m.z (t,u) := by
    unfold past Cell.mass
    rw [← integral_const_mul]
    exact setIntegral_congr_fun unit.meas (fun u _ => by unfold integrand kern;ring)
  have hz (t : ℝ) :
      v.z t * last m t = ∫ u in unit.dom, integrand m.x v.z (u,t) := by
    unfold last future Cell.mass
    rw [← integral_const_mul]
    exact setIntegral_congr_fun unit.meas (fun u _ => by unfold integrand kern;ring)
  let x := fun t => v.x t * past m.z t
  let z := fun t => v.z t * last m t
  have xi : Integrable x μ := by
    unfold x;simp only [hx]
    exact (v.nx.form_ig m.nz).integral_prod_left
  have zi : Integrable z μ := by
    unfold z;simp only [hz]
    exact (m.nx.form_ig v.nz).integral_prod_right
  have xb : unit.mass x = harm v m := by
    rw [harm,form,integral_prod _ (v.nx.form_ig m.nz)]
    simp only [Cell.mass,x,hx]
  have zb : unit.mass z = harm m v := by
    rw [harm,form,integral_prod_symm _ (m.nx.form_ig v.nz)]
    simp only [Cell.mass,z,hz]
  have hb : bill m L v = fun t => x t + z t + threshold*v.c t + L*v.x t := by
    ext t;unfold bill first x z;ring
  rw [hb]
  have ci := v.nc.ig.const_mul threshold
  have li := v.nx.ig.const_mul L
  refine ⟨((xi.add zi).add ci).add li,?_⟩
  unfold Cell.mass
  rw [integral_add (f:=fun t => x t + z t + threshold*v.c t)
      (g:=fun t => L*v.x t) ((xi.add zi).add ci) li,
    integral_add (f:=fun t => x t+z t) (g:=fun t => threshold*v.c t) (xi.add zi) ci,
    integral_add xi zi,integral_const_mul,integral_const_mul]
  unfold drift vol fuel
  unfold Cell.mass at *
  linarith only [xb,zb]

theorem Best.point {m : Plan} (h : m.Best) :
    ∃ L : ℝ, ∀ᵐ t ∂μ, ∀ r : ℝ, m.bill L m t ≤ H (m.first L t) (m.last t) r := by
  obtain ⟨L,hL⟩ := h.multiplier
  refine ⟨L,ae_parameters ?_ ?_⟩
  · intro t
    exact isClosed_le continuous_const (show Continuous (H _ _) from by unfold H;fun_prop)
  intro r
  let w := single r
  have he (t) : H (m.first L t) (m.last t) r = m.bill L (steady w) t := (single_H _ _ _).symm
  simp only [he]
  have ha := (m.integrated L m).1
  have hb := (m.integrated L (steady w)).1
  apply ae_le_of_forall_setIntegral_le ha hb
  intro S hS _
  obtain ⟨u,hu,hu'⟩ := m.patch w hS
  have hi := (m.integrated L u).1
  have ha' : (∫ t, m.bill L m t ∂μ) ≤ ∫ t, m.bill L u t ∂μ := by
    change unit.mass _ ≤ unit.mass _
    rw [(m.integrated L m).2,(m.integrated L u).2,h.1,mul_zero,add_zero]
    exact hL u
  have hs : (∫ t in S, m.bill L u t ∂μ) = ∫ t in S, m.bill L (steady w) t ∂μ := by
    apply setIntegral_congr_fun hS
    intro t ht
    rw [bill,(hu t ht).1,(hu t ht).2.1,(hu t ht).2.2]
    rfl
  have ht : (∫ t in Sᶜ, m.bill L u t ∂μ) = ∫ t in Sᶜ, m.bill L m t ∂μ := by
    apply setIntegral_congr_fun hS.compl
    intro t ht
    rw [bill,(hu' t ht).1,(hu' t ht).2.1,(hu' t ht).2.2]
    rfl
  rw [←integral_add_compl hS ha,←integral_add_compl hS hi,hs,ht] at ha'
  exact le_of_add_le_add_right ha'

end Plan

def Minimum (y q : ℝ) (w : Mix) := ∀ r : ℝ, price y q w ≤ H y q r

theorem support {M : ℝ} {m : ℝ → Mix} (hm : Schedule M m)
    (hz : I m + threshold * (A m+B m) = 0) :
    ∃ L : ℝ, ∀ᵐ t ∂μ, Minimum (past (Z m) t+L) (future (X m) t) (m t) := by
  let a : Plan := Plan.ofBook ⟨(m 0).buy.zn.trans (hm.buy.cap _),hm.buy,hm.sell⟩
  have hb : a.Best := by
    refine ⟨hm.balanced,?_⟩
    have he : a.fuel = A m + B m := (show Nice (square m) from ⟨_,hm.a⟩).mass_add ⟨_,hm.b⟩
    rw [Plan.value,he]
    exact hz
  exact hb.point

end Impact.Choice
