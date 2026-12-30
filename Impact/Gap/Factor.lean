import Impact.Gap.Data
/-! Interpretation of the approximate Gram factor, including its offset. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

def digit (v : List ℕ) (k : ℕ) : ℝ := v[k]?.getD 0
def factor (n : ℕ) (u : Node) (i : Fin n) := digit u.vec i - off

theorem sum_digit (n : ℕ) (a : List ℕ) (h : a.length = n) :
    ∑ i : Fin n, digit a i.val = (a.sum:ℝ) := by
  induction a generalizing n with
  | nil => subst n;simp
  | cons x xs ih =>
    subst n
    rw [List.length_cons,Fin.sum_univ_succ,List.sum_cons,Nat.cast_add]
    exact congrArg ((x:ℝ)+·) (ih _ rfl)

theorem dot_digit (n : ℕ) (a b : List ℕ) (ha : a.length = n) (hb : b.length = n) :
    ∑ i : Fin n, digit a i.val * digit b i.val = (dot a b:ℝ) := by
  induction a generalizing b n with
  | nil => subst n;simp [dot]
  | cons x xs ih =>
    subst n
    cases b with
    | nil => simp at hb
    | cons y ys =>
      rw [List.length_cons,Fin.sum_univ_succ,dot,Nat.cast_add,Nat.cast_mul]
      exact congrArg ((x:ℝ)*y+·) (ih _ ys rfl (Nat.succ.inj hb))

theorem inner_eq {n : ℕ} {u v : Node} (h : consistent n u = true) (k : consistent n v = true) :
    Gram.inner (factor n u) (factor n v) =
      (dot u.vec v.vec:ℝ) + (n:ℝ)*off^2 - (off:ℝ)*(u.tot+v.tot) := by
  simp only [consistent,Bool.and_eq_true,beq_iff_eq] at h k
  have he : ∀ a b d : ℝ, (a-d)*(b-d) = a*b - d*a - d*b + d^2 := by intros;ring
  simp only [Gram.inner,factor,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_digit n u.vec h.1.1,sum_digit n v.vec k.1.1,dot_digit n u.vec v.vec h.1.1 k.1.1,h.1.2,k.1.2]
  ring

theorem near_sound {n : ℕ} {u v : Node} (h : consistent n u = true) (k : consistent n v = true)
    (hv : near n u v = true) :
    |((K:ℝ)-conn u v) + (if u.i=v.i then (u.diag:ℝ)-n*err else 0)
      - Gram.inner (factor n u) (factor n v)| ≤ (err:ℝ) := by
  rw [inner_eq h k]
  let l := K + (if u.i = v.i then u.diag else 0) + off*(u.tot+v.tot)
  let r := conn u v + (if u.i = v.i then n*err else 0) + dot u.vec v.vec + n*off^2
  have hh : (l:ℝ) ≤ r+(err:ℝ) ∧ (r:ℝ) ≤ l+(err:ℝ) := by
    exact_mod_cast (show l ≤ r+err ∧ r ≤ l+err by simpa [near,l,r] using hv)
  unfold l r at hh
  split <;> rename_i he <;> simp [he,K] at hh ⊢ <;> apply abs_le.mpr <;> constructor <;> linarith only [hh]

variable (L : List Node)

theorem pos_sound (hw : chain L = true) (ha : ∀ i : Fin L.length, arithmetic L (L.get i) = true) :
    Positive (fun i => ((L.get i).diag:ℝ)/J) (fun i j => (link (L.get i) (L.get j):ℝ)/J)
      ((K:ℝ)/J) := by
  have aux (i j : Fin L.length) (hi : j ≤ i) :
      |(K:ℝ) - ((link (L.get i) (L.get j):ℝ) + link (L.get j) (L.get i)) +
        (if i=j then ((L.get i).diag:ℝ) - L.length*err else 0) -
        Gram.inner (factor L.length (L.get i)) (factor L.length (L.get j))| ≤ (err:ℝ) := by
    have hu := ha i
    have hv := ha j
    simp only [arithmetic,Bool.and_eq_true,List.all_eq_true] at hu hv
    have hh := hu.1.2 (L.get j) (L.get_mem j)
    have he : (L.get j).i ≤ (L.get i).i := by
      rw [index hw i,index hw j]
      exact hi
    simp only [pair,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr he,
      false_or] at hh
    have hk := near_sound hu.1.1 hv.1.1 hh.2
    simpa only [conn,Nat.cast_add,index hw i,index hw j,Fin.val_inj] using hk
  apply Gram.rescale (J:=J) (T:=fun i => ((L.get i).diag:ℝ))
    (C:=fun i j => (link (L.get i) (L.get j):ℝ)) (k:=K) _ Jpos
  apply Gram.accept (fun i => factor L.length (L.get i)) (Nat.cast_nonneg err)
  intro i j
  rw [Fintype.card_fin]
  rcases le_or_gt j i with h|h
  · exact aux i j h
  · have ht := aux j i h.le
    simp only [Edges,if_neg h.ne,if_neg h.ne',Gram.inner] at ht ⊢
    rw [add_comm (link (L.get i) (L.get j):ℝ)]
    simp_rw [mul_comm (factor L.length (L.get i) _) _]
    exact ht

end Panels
end Impact.Gap
