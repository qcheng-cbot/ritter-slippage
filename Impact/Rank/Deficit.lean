import Impact.Rank.Factor

/-! Replace a positive graph by a rank-two correction and keep the
two squared linear moments on the left. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
open Gap Gap.Panels

variable {ι : Type} [Fintype ι]

theorem deficit {R H T a b : ι → ℝ} {C k : ι → ι → ℝ}
    (ht : ∀ i, 0 ≤ T i)
    (h : ∀ i, T i*R i ≤ H i + ∑ j, Cone.loads C k i j * R j)
    (hp : Positive T (adjusted (Cone.tiltedC C k) a b) 0) (U V : ι → ℝ)
    (hv : ∀ i, 0 ≤ V i) (h2 : ∀ i, U i^2 ≤ V i*R i) :
    0 ≤ (∑ i, H i * V i) + Cone.charge C k R U V + (∑ i, a i*U i)^2 + (∑ i, b i*U i)^2 := by
  rw [Cone.charge_eq]
  have he : (∑ i, T i*U i^2) ≤
      (∑ i, H i*V i) + ∑ i, (∑ j, Cone.loads C k i j * R j)*V i := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (h2 i) (ht i),
      mul_le_mul_of_nonneg_right (h i) (hv i)]
  have ha := hp U
  rw [adjusted_sum] at ha
  linarith only [ha,he]

theorem rowSum_eq (f : Entry → Entry → ℕ) (u : Entry) (M : List Entry) :
    (rowSum f u M : ℝ) = ∑ i : Fin M.length, (f u (M.get i) : ℝ) := by
  induction M with
  | nil => simp [rowSum]
  | cons v M ih =>
    rw [rowSum,Nat.cast_add,ih]
    simp only [List.length_cons,Fin.sum_univ_succ,List.get_eq_getElem,Fin.val_zero,
      List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]

theorem floor_discount {m : ℕ} {x : ℝ} (hl : (m:ℝ) ≤ x) (hr : x ≤ (m:ℝ)+2)
    (c p : ℕ) {q : ℕ} (hq : 0 < q) :
    (c:ℝ)*m-((p*(m+2)/q+1:ℕ):ℝ) ≤ (c-(p:ℝ)/q)*x := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hb : (p:ℝ)*((m:ℝ)+2) < (q:ℝ)*((p*(m+2)/q+1:ℕ):ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (p*(m+2)) hq
  have he : (p:ℝ)/q*x ≤ ((p*(m+2)/q+1:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hq',mul_comm _ (q:ℝ)]
    exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans hb.le
  linarith only [he,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg c)]

theorem link_discount (u v : Entry) {x : ℝ} (hl : (v.node.m:ℝ) ≤ x)
    (hr : x ≤ (v.node.m:ℝ)+2) :
    (credit u v:ℝ)-debit u v ≤ (feeScale:ℝ) * ((link u.node v.node:ℝ) * Cone.westFee (tilt u v)
      + (link v.node u.node:ℝ) * Cone.eastFee (tilt v u)) * x := by
  have hq : 0 < code u v := Nat.succ_pos _
  have hu := floor_discount hl hr 4375000 (1845435*tiltScale^3) (pow_pos hq 3)
  have hv := floor_discount hl hr 2625000 (95435*(code v u)^5)
    (show 0 < tiltScale^5 by decide)
  have hx : (code u v:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hq)
  have ha : (4375000:ℝ)-(↑(1845435*tiltScale^3:ℕ):ℝ)/↑(code u v ^ 3:ℕ) =
      (feeScale:ℝ)*Cone.westFee (tilt u v) := by
    norm_num [Cone.westFee,tilt,tiltScale,feeScale]
    field_simp
    ring
  have hb : (2625000:ℝ)-(↑(95435*(code v u)^5:ℕ):ℝ)/↑(tiltScale^5:ℕ) =
      (feeScale:ℝ)*Cone.eastFee (tilt v u) := by
    norm_num [Cone.eastFee,tilt,tiltScale,feeScale]
    ring
  norm_num only [Nat.cast_ofNat] at hu hv
  rw [ha] at hu
  rw [hb] at hv
  unfold credit debit
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (link u.node v.node)),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (link v.node u.node))]

namespace MatrixData
variable {N : List Node} {L : List Site} {M : List Entry} (h : MatrixData N L M)

def newH (i : Fin N.length) := rowH N i - h.fee i


theorem sum_eq (f : Entry → Entry → ℕ) (u : Entry) :
    (rowSum f u M : ℝ) = ∑ j : Fin N.length, (f u (h.row j):ℝ) := by
  rw [rowSum_eq]
  exact Fintype.sum_equiv (finCongr h.sizes.1) _ _ (fun _ => rfl)

theorem row_price (r : Run N) (i j : Fin N.length) :
    (credit (h.row i) (h.row j):ℝ)-debit (h.row i) (h.row j) ≤
      (feeScale:ℝ)*J*scaleR*(Cone.loads (rowC N) h.k i j * R (density (N.get j))) := by
  have hl : ((h.row j).node.m:ℝ) ≤ (scaleR:ℝ)*R (density (N.get j)) := by
    rw [h.orig,mul_comm]
    exact (div_le_iff₀ scaleR_pos).mp (r.mass j).1
  have hr : (scaleR:ℝ)*R (density (N.get j)) ≤ ((h.row j).node.m:ℝ)+2 := by
    rw [h.orig,mul_comm]
    exact (le_div_iff₀ scaleR_pos).mp (r.mass j).2
  refine (link_discount (h.row i) (h.row j) hl hr).trans (le_of_eq ?_)
  simp only [Cone.loads,k,rowC,h.orig]
  have hp := Jpos
  field_simp

theorem row_bound (r : Run N) (i : Fin N.length) :
    h.diag i*R (density (N.get i)) ≤
      h.newH i + ∑ j, Cone.loads (rowC N) h.k i j * R (density (N.get j)) := by
  refine le_trans (mul_le_mul_of_nonneg_left (r.mass i).2
    (div_nonneg (Nat.cast_nonneg _) Jpos.le)) ?_
  have hh := h.checked i
  simp only [Entry.pass,Bool.and_eq_true,decide_eq_true_eq,h.orig] at hh
  have he : (feeScale:ℝ)*(((h.row i).diag:ℝ)*((N.get i).m+2) +
      ((N.get i).H.b+((h.row i).site.fee:ℝ)*fieldScale)*scaleR) + (rowSum debit (h.row i) M:ℝ) ≤
      (feeScale:ℝ)*((N.get i).H.a:ℝ)*scaleR + (rowSum credit (h.row i) M:ℝ) := by
    exact_mod_cast hh.2
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun j _ => h.row_price r i j
  rw [Finset.sum_sub_distrib,←h.sum_eq,←h.sum_eq,←Finset.mul_sum] at hs
  unfold newH diag fee rowH Z.val
  norm_num [fieldScale,feeScale,J,scaleR] at hs he ⊢
  linarith only [he,hs]

theorem graph (r : Run N) {Y x : ℝ → ℝ} (s : Signal profile.p Y x) :
    0 ≤ (∑ i, h.newH i * V (density (N.get i)) x) +
      Cone.charge (rowC N) h.k (fun i => R (density (N.get i)))
        (fun i => U (density (N.get i)) x) (fun i => V (density (N.get i)) x) +
      (∑ i, h.a i * U (density (N.get i)) x)^2 + (∑ i, h.b i * U (density (N.get i)) x)^2 := by
  have ha := r.split
  apply deficit (fun i => div_nonneg (Nat.cast_nonneg _) Jpos.le)
    (h.row_bound r) (h.psd r) _ _ (fun i => ha.V_nn i x)
  · intro i
    apply quadratic (unit.mass_nn (ha.nn i)) (ha.V_nn i x) (ha.variance i s.cx)

end MatrixData
end Impact.Rank

