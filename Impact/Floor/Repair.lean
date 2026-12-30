import Impact.Floor.Uniform
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice Finset
variable {n : ℕ} {p : Grid (Fin n)}

theorem pair_bound {a b : ℝ} {u v : Fin n → Mix}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i, |readX u i| ≤ a) (hz : ∀ i, |readZ v i| ≤ b) :
    pairCost p u v ≤ a*b := by
  calc
    _ ≤ (∑ i, ∑ j, W (p.cell i) (p.cell j)) * (a*b) := by
      simp only [pairCost,Tiles.mat,sum_mul]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (W_nn _ _)
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (hx i) (hz j) (abs_nonneg _) ha
    _ ≤ _ := by
      rw [total_W]
      linarith only [mul_nonneg ha hb]

theorem correction_aux (p : Grid (Fin n)) (u v : Fin n → Mix)
    {d : ℝ} (hd : 0 ≤ d) (hv : net p u+d*net p v=0) :
    0 ≤ p.J u + d*(pairCost p u v+pairCost p v u + d*p.J v) +
      threshold*((1+d)*(p.D u+d*p.D v)) := by
  have hp : 0 < 1+d := by linarith
  have hm : Portion (1/(1+d)) (d/(1+d)) :=
    ⟨by positivity,by positivity,by rw [←add_div,div_self hp.ne']⟩
  have he : net p (merge hm u v) = 0 := by
    rw [net_merge,div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,one_mul,hv,zero_div]
  have ht := threshold_safe.table p _ he
  have hu := ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (D_merge hm u v) threshold_nn))
  rw [←own,left_merge,right_merge,right_merge,own,own] at hu
  field_simp at hu
  linarith only [hu]

theorem repair (p : Grid (Fin n)) (u : Fin n → Mix)
    (hx : ∀ i, |readX u i| ≤ 100000000) (hz : ∀ i, |readZ u i| ≤ 10000)
    (hc : p.D u ≤ 4) (hd : |net p u| ≤ 1) :
    0 ≤ p.J u+threshold*p.D u+110000000*|net p u| := by
  let d := |net p u|
  let v : Fin n → Mix := fun _ => single (if net p u ≤ 0 then 1 else -1)
  have hq : 0 ≤ d := abs_nonneg _
  have he : net p u+d*net p v=0 := by
    unfold v d
    rw [fixed]
    split
    next h => rw [abs_of_nonpos h];norm_num
    next h => rw [abs_of_pos (lt_of_not_ge h)];norm_num
  have hf (i) : |readX v i| ≤ 1 ∧ |readZ v i| ≤ 1 ∧ (v i).cost=2 := by
    unfold v readX readZ
    split <;> norm_num [(single_fields _).1,(single_fields _).2.1,(single_fields _).2.2]
  have hg : p.D v=2 := by
    simp only [Tiles.D,fun i => (hf i).2.2,←sum_mul,p.sum_len,unit_len,one_mul]
  have ha (i) := (hf i).1
  have hb (i) := (hf i).2.1
  have hJ : pairCost p u v+pairCost p v u+d*p.J v ≤ 100010001 := by
    have h1 := pair_bound (p:=p) (by norm_num) (by norm_num) hx hb
    have h2 := pair_bound (p:=p) (by norm_num) (by norm_num) ha hz
    have h3 := pair_bound (p:=p) (by norm_num) (by norm_num) ha hb
    rw [own] at h3
    linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hq,show d ≤ 1 from hd]
  have hD : threshold*((1+d)*(p.D u+d*p.D v)) ≤ threshold*p.D u+8*d := by
    have ht : (1+d)*(p.D u+d*p.D v) ≤ p.D u+8*d := by
      rw [hg]
      linarith only [mul_le_mul_of_nonneg_left hc hq,
        mul_le_mul_of_nonneg_left (show d ≤ 1 from hd) hq]
    linarith only [mul_le_mul_of_nonneg_left ht threshold_nn,
      mul_le_mul_of_nonneg_right threshold_basic hq,hq]
  change 0 ≤ p.J u+threshold*p.D u+110000000*d
  linarith only [correction_aux p u v hq he,mul_le_mul_of_nonneg_left hJ hq,hD,hq]

end Impact.Floor
