import Impact.Finite.Bilinear
/-! An exact finite change in the unbounded domain. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.FiniteRate
open Strict Relax

variable {x v w : ℝ → ℝ}

theorem charge (hv : Sq v) : Integrable (fun t => fee (v t)) μ ∧
    expense v = unit.mass (fun t => fee (v t)) :=
  ⟨hv.integrable_sq.add (integr hv).abs,
    (integral_add hv.integrable_sq (integr hv).abs).symm⟩

def bill (v w : ℝ → ℝ) (s t : ℝ) :=
  (w t-v t)*past (fun u => root (w u)) t +
  (root (w t)-root (v t))*future v t + s*(fee (w t)-fee (v t))

theorem difference (hv : Sq v) (hw : Sq w) (s : ℝ) :
    Integrable (bill v w s) μ ∧ value w s-value v s = unit.mass (bill v w s) := by
  let y := fun t => root (v t)
  let z := fun t => root (w t)
  have hy : Sq y := signed hv
  have hz : Sq z := signed hw
  have ha : Integrable (fun t => (w t-v t)*past z t) μ := (forward (hw.sub hv) hz).1
  have hb : Integrable (fun t => (z t-y t)*future v t) μ := (backward hv (hz.sub hy)).1
  have hc : Integrable (fun t => fee (w t)-fee (v t)) μ := (charge hw).1.sub (charge hv).1
  refine ⟨(ha.add hb).add (hc.const_mul _),?_⟩
  have he1 : unit.mass (fun t => (w t-v t)*past z t) =
      form unit unit w z - form unit unit v z := by
    rw [(forward hw hz).2,(forward hv hz).2]
    simp only [sub_mul]
    exact integral_sub (forward hw hz).1 (forward hv hz).1
  have he2 : unit.mass (fun t => (z t-y t)*future v t) =
      form unit unit v z - form unit unit v y := by
    rw [(backward hv hz).2,(backward hv hy).2]
    simp only [sub_mul]
    exact integral_sub (backward hv hz).1 (backward hv hy).1
  have he3 : unit.mass (fun t => fee (w t)-fee (v t)) = expense w - expense v := by
    rw [(charge hw).2,(charge hv).2]
    exact integral_sub (charge hw).1 (charge hv).1
  have he : unit.mass (bill v w s) = unit.mass (fun t => (w t-v t)*past z t) +
      unit.mass (fun t => (z t-y t)*future v t) +
      s * unit.mass (fun t => fee (w t)-fee (v t)) := by
    unfold Cell.mass
    rw [←integral_const_mul,←integral_add ha hb]
    exact integral_add (ha.add hb) (hc.const_mul _)
  rw [he,he1,he2,he3]
  change form unit unit w z + s*expense w - (form unit unit v y+s*expense v) = _
  ring

theorem past_bound_sq (hv : Sq v) {t : ℝ} (ht : t ∈ unit.dom) :
    (past (fun u => root (v u)) t)^2 ≤ 2 * size v := by
  have he := schwarz (past_k t) (signed hv)
  have hh : energy (fun u => G (t-u)) ≤ 2 := by
    change unit.mass (fun u => G2 (t-u)) ≤ _
    rw [row2,F2_zero (sub_nonpos.mpr (show t ≤ 1 from ht.2)),sub_zero]
    exact (F2_mono (show t ≤ 1 from ht.2)).trans_eq (by norm_num [F2])
  have hn : energy (fun t => root (v t)) = size v := by simp only [energy,size,root_sq]
  rw [hn] at he
  exact he.trans (mul_le_mul_of_nonneg_right hh (size_nn v))

theorem future_bound_sq (hv : Sq v) {t : ℝ} (ht : t ∈ unit.dom) :
    (future v t)^2 ≤ 2 * energy v := by
  have he := schwarz (future_k t) hv
  have h0 : 0 ≤ t := ht.1.le
  have hh : energy (fun u => G (u-t)) ≤ 2 := by
    change unit.mass (fun u => G2 (u-t)) ≤ _
    rw [col2,F2_zero (sub_nonpos.mpr h0),sub_zero]
    exact (F2_mono (show 1-t ≤ 1 by linarith)).trans_eq (by norm_num [F2])
  exact he.trans (mul_le_mul_of_nonneg_right hh (energy_nn v))

end Impact.FiniteRate
