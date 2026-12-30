import Impact.Gap.Factor
import Impact.Gap.Moments
import Impact.Gap.Bound
/-! Row inequalities, positivity and the single-time test. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

variable (L : List Node)

theorem link_sum (u : Node) : (linkSum u L:ℝ) =
    ∑ i : Fin L.length, (conn u (L.get i):ℝ)*(L.get i).m := by
  induction L with
  | nil => simp [linkSum]
  | cons v L ih =>
    rw [linkSum,Nat.cast_add,Nat.cast_mul,ih]
    simp only [List.length_cons,Fin.sum_univ_succ,List.get_eq_getElem,Fin.val_zero,
      List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]

def rowH (i : Fin L.length) := (L.get i).H.val/J
def rowD (i : Fin L.length) := ((L.get i).diag:ℝ)/J
def rowC (i j : Fin L.length) := (link (L.get i) (L.get j):ℝ)/J

theorem total_eq : (totalR L:ℝ) =
    ∑ i : Fin L.length, (((L.get i).m:ℝ)+2) := by
  induction L with
  | nil => simp [totalR]
  | cons v L ih =>
    rw [totalR,Nat.cast_add,Nat.cast_add,ih]
    simp only [List.length_cons,Fin.sum_univ_succ,List.get_eq_getElem,Fin.val_zero,Nat.cast_ofNat,
      List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]

theorem scalar (u : Node) (h : arithmetic L u = true) :
    ((u.diag:ℝ)/J) * (((u.m:ℝ)+2)/scaleR) + (K:ℝ)/J * eps * ((totalR L:ℝ)/scaleR) ≤
      u.H.val/J + (linkSum u L:ℝ)/(J*scaleR:ℝ) := by
  simp only [arithmetic,Bool.and_eq_true,decide_eq_true_eq] at h
  have he : (1000:ℝ)*((u.diag:ℝ)*(u.m+2)+(u.H.b:ℝ)*scaleR)+36*K*totalR L ≤
      1000*((u.H.a:ℝ)*scaleR+linkSum u L) := by exact_mod_cast h.2
  have hj := Jpos
  have hd := scaleR_pos
  unfold Z.val eps
  field_simp
  linarith only [he]

namespace Run
variable {L} (h : Run L)
include h

theorem graph_ok : Graph (fun i : Fin L.length => R (density (L.get i)))
    (rowH L) (rowD L) (rowC L) ((K:ℝ)/J) := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) Jpos.le,
    fun i => div_nonneg (Nat.cast_nonneg _) Jpos.le,?_,pos_sound L h.chain h.arith⟩
  intro i
  have he : ∑ j : Fin L.length, R (density (L.get j)) ≤ (totalR L:ℝ)/scaleR := by
    rw [total_eq,Finset.sum_div]
    exact Finset.sum_le_sum (fun j _ => (h.mass j).2)
  have hk := div_nonneg (Nat.cast_nonneg (α:=ℝ) K) Jpos.le
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (h.mass i).2
    (div_nonneg (Nat.cast_nonneg _) Jpos.le))
    (mul_le_mul_of_nonneg_left he (mul_nonneg hk (show 0 ≤ eps by norm_num [eps]))))
    ((scalar L _ (h.arith i)).trans ?_)
  refine add_le_add le_rfl ?_
  rw [link_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hc : Edges (rowC L) i j = (conn (L.get i) (L.get j):ℝ)/J := by
    rw [Edges,rowC,rowC,conn,Nat.cast_add,add_div]
  rw [hc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.mass j).1
    (div_nonneg (Nat.cast_nonneg _) Jpos.le))
  ring

theorem point : Potential profile.p (fun t => ell t*profile.f t) (fun t => ell (1-t)*profile.g t)
    0 (fun i : Fin L.length => density (L.get i)) (rowH L) := by
  intro t ht ht1
  obtain ⟨i,j,hij,he⟩ := h.segment ht
  have hh := (h.face hij he).potential profile (unit.sub ht) ht.1 ht1
  unfold HR at hh
  rw [blend_ramp (h.adj hij),mul_comm _ (rho _ _)] at hh
  rw [h.two hij he]
  exact hh

theorem support {i j : Fin L.length} (hij : i.val+1=j.val) {t : ℝ}
    (ht : t ∈ Ioc (L.get i).tick (L.get j).tick) :
    blend (L.get i) (L.get j) t (L.get i).gain (L.get j).gain * amp t * profile.p t^2 ≤ pow34 t := by
  have he := (h.face hij ht).1
  unfold AR at he
  rw [blend_ramp (h.adj hij)] at he
  simpa only [Z.val,Nat.cast_zero,sub_zero,Node.gain] using he

end Run
end Panels
end Impact.Gap
