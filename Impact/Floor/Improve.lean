import Impact.Floor.Block
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Finset
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix} {i j : Fin n}

theorem quadratic (hn : Step n h) :
    (∑ i, ∑ j, weightRow hn i j*(10^13*h*amp h j)) ≤
      3*10^13*h^2*∑ j : Fin n, amp h j := by
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←sum_mul]
  have ht := (hn.range_amp j).1
  have hh := hn.pos
  linarith only [mul_le_mul_of_nonneg_right (col_size hn j)
    (show 0 ≤ 10^13*h*amp h j by positivity)]

theorem direction (hw : Regular h s g L w) (i : Fin n) :
    h*dx h w i*up h (readZ w) i-h*dz h w i*pastEnd h (readX w) i ≤
      -(10^129)*h^2*amp h i := by
  rw [dx,dz]
  by_cases hi : toEnd h i ≤ tiny
  · have he := hw.gain hi (base_nn h i) (hw.step.base_le i)
    linarith only [mul_le_mul_of_nonneg_left he
      (mul_nonneg hw.step.pos.le (hw.step.range_amp i).1)]
  simp [amp,hi]

theorem linear (hw : Regular h s g L w) :
    (∑ i : Fin n, ∑ j : Fin n, (h*rad h*contrast ((i:ℤ)-j)*dx h w i*readZ w j -
        h*rad h*contrast ((i:ℤ)-j)*readX w i*dz h w j)) ≤
      -(10^129)*h^2*∑ j : Fin n, amp h j := by
  simp only [sum_sub_distrib]
  conv_lhs => rhs;rw [sum_comm]
  rw [mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun i _ => le_trans ?_ (direction hw i)
  simp only [up,pastEnd,mul_sum,←sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => by ring)

theorem moved_J (hn : Small n h) (hw : Regular h s g L w) :
    (duo hn.toStep).J (moved hn w) ≤ (equal n hn.nat).J w -
      10^128*h^2*∑ j : Fin n, amp h j := by
  rw [payment_sum]
  apply (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => block_bound hn hw.toStation i j))).trans
  simp only [sum_add_distrib]
  change (equal n hn.nat).J w + _ + _ ≤ _
  linarith only [linear hw,quadratic hn.toStep,mul_nonneg (sq_nonneg h)
    (sum_nonneg (s:=univ) fun j _ => (hn.toStep.range_amp j).1)]

theorem improve_by (hn : Small n h) (hw : Regular h s g L w)
    {t : ℝ} (hq : s ≤ t) (hb : t ≤ threshold)
    (he : 0 ≤ (duo hn.toStep).J (moved hn w) + t*(duo hn.toStep).D (moved hn w)) :
    h^2*(∑ i : Fin n, amp h i) ≤ t-s := by
  have hp := mul_nonneg (sq_nonneg h)
    (sum_nonneg (s:=univ) fun j _ => (hn.toStep.range_amp j).1)
  have hf := mul_le_mul_of_nonneg_left (moved_D hn hw.toStation) (hw.champ.fee.le.trans hq)
  linarith only [he,hf,hw.champ.zero,moved_J hn hw,
    mul_le_mul_of_nonneg_right (hb.trans threshold_basic) hp,
    mul_le_mul_of_nonneg_left hw.champ.D.2 (sub_nonneg.mpr hq),hp]

theorem improve (hn : Small n h) (hw : Regular h s g L w) :
    h^2*(∑ i : Fin n, amp h i) ≤ threshold-s := by
  have hq : s ≤ threshold := by
    by_contra! ha
    have ht := threshold_safe.table _ _ hw.champ.bal
    linarith only [ht,hw.champ.zero,mul_lt_mul_of_pos_right ha
      (lt_of_lt_of_le (by norm_num) hw.champ.D.1)]
  exact improve_by hn hw hq le_rfl (threshold_safe.table _ _ (moved_bal hn hw.champ.bal))

end Impact.Floor
