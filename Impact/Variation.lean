import Impact.Inventory
/-!
The exact change of the cost under a perturbation supported in a cell.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict
variable {v x y : ℝ → ℝ}

def past (y : ℝ → ℝ) (t : ℝ) := unit.mass fun s => G (t-s) * y s

theorem past_integrable (hx : Continuous x) (hy : Continuous y) :
    IntegrableOn (fun t => x t * past y t) unit.dom := by
  have he (t : ℝ) : x t * past y t = ∫ u in unit.dom, integrand x y (t,u) := by
    unfold past Cell.mass
    rw [← integral_const_mul]
    exact setIntegral_congr_fun unit.meas (fun u _ => by
      change x t * (G (t-u)*y u) = G (t-u)*(x t*y u)
      ring)
  simp only [he]
  exact (integrand_int unit unit hx hy).integral_prod_left

theorem future_integrable (hx : Continuous x) (hy : Continuous y) :
    IntegrableOn (fun t => y t * future x t) unit.dom := by
  have he (t : ℝ) : y t * future x t = ∫ u in unit.dom, integrand x y (u,t) := by
    unfold future Cell.mass
    rw [← integral_const_mul]
    exact setIntegral_congr_fun unit.meas (fun u _ => by
      change y t * (G (u-t)*x u) = G (u-t)*(x u*y t)
      ring)
  simp only [he]
  exact (integrand_int unit unit hx hy).integral_prod_right

theorem past_bound (hv : Continuous v) {M : ℝ} (hM : ∀ t ∈ unit.closed, |v t| ≤ M)
    (t : ℝ) (ht : t ∈ unit.dom) :
    |past (fun s => root (v s)) t| ≤ (M+1)*(4/3) := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM t (unit.sub ht))
  apply (abs_mass unit).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (unit_row_le ht) (by positivity))
  rw [← unit.mass_mul]
  apply setIntegral_mono_on
    (mul_on unit (G_intL _ _) (v:=fun s => root (v s)) (by fun_prop)).abs
    ((G_intL _ _).const_mul _) unit.meas
  intro u hu
  rw [abs_mul,abs_of_nonneg (G_nn _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (G_nn _)
  nlinarith [sq_abs (root (v u)),root_sq (v u),hM u (unit.sub hu),sq_nonneg (|root (v u)|-1)]

def fee (x : ℝ) := x^2+|x|
def value (v : ℝ → ℝ) (s : ℝ) := impact v + s * expense v

theorem expense_fee (hv : Continuous v) : expense v = unit.mass (fun t => fee (v t)) :=
  (unit.mass_add (hv.pow 2) hv.abs).symm

def changeAt (v x : ℝ → ℝ) (s t : ℝ) :=
  x t * past (fun u => root (v u+x u)) t +
  (root (v t + x t) - root (v t)) * future v t +
  s * (fee (v t + x t) - fee (v t))

theorem change (hv : Continuous v) (hx : Continuous x) (s : ℝ) :
    IntegrableOn (changeAt v x s) unit.dom ∧
    value (v+x) s - value v s = unit.mass (changeAt v x s) := by
  let z := fun u => root (v u+x u)
  let y := fun u => root (v u)
  have hz : Continuous z := by unfold z;fun_prop
  have hy : Continuous y := by unfold y;fun_prop
  have ha := past_integrable hx hz
  have hb := future_integrable hv (hz.sub hy)
  have hc : Continuous (fun t => fee (v t + x t) - fee (v t)) := by unfold fee;fun_prop
  have hd := (unit.intg hc).const_mul s
  refine ⟨(ha.add hb).add hd,?_⟩
  have he1 : form unit unit (v+x) z =
      form unit unit v z + unit.mass (fun t => x t * past z t) := by
    rw [form_eq (x:=v+x) _ _ (hv.add hx) hz,form_eq _ _ hv hz]
    simp only [Pi.add_apply,add_mul,Cell.mass,past]
    exact integral_add (past_integrable hv hz) ha
  have he2 : form unit unit v z - form unit unit v y =
      unit.mass (fun t => (z t-y t) * future v t) := by
    rw [form_swap _ _ hv hz, form_swap _ _ hv hy]
    simp only [sub_mul,Cell.mass,future]
    exact (integral_sub (future_integrable hv hz) (future_integrable hv hy)).symm
  have he3 : expense (v+x) - expense v = unit.mass (fun t => fee (v t+x t)-fee (v t)) := by
    rw [expense_fee (v:=v+x) (hv.add hx), expense_fee hv]
    exact (unit.mass_sub (by simp only [fee,Pi.add_apply];fun_prop) (by unfold fee;fun_prop)).symm
  have he : unit.mass (changeAt v x s) = unit.mass (fun t => x t * past z t) +
      unit.mass (fun t => (z t-y t) * future v t) +
      s * unit.mass (fun t => fee (v t+x t)-fee (v t)) := by
    unfold Cell.mass
    rw [← integral_const_mul,← integral_add ha hb]
    exact integral_add (ha.add hb) hd
  rw [he]
  change form unit unit (v+x) z + s * expense (v+x) -
    (form unit unit v y+s * expense v) = _
  rw [he1,← he2,← he3]
  ring

theorem localize (c : Cell) (h : c.dom ⊆ unit.dom) (f : ℝ → ℝ)
    (h0 : ∀ t ∉ c.dom, f t = 0) : unit.mass f = c.mass f := by
  rw [Cell.mass,Cell.mass, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => h0 t (mt (@h t) ht)),setIntegral_eq_integral_of_forall_compl_eq_zero h0]

theorem change_zero (s : ℝ) {t : ℝ} (ht : x t = 0) : changeAt v x s t = 0 := by
  simp [changeAt,ht]

end Strict
end Impact
