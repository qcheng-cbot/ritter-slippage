import Impact.Floor.Feasible
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Ritter
variable {n : ℕ} {h s : ℝ} {p : Grid (Fin n)}

namespace Box
variable {y : Chart n}
def table (hy : y ∈ feasible p) (i : Fin n) : Mix :=
  ⟨decode (y i).1 (hy.1.1 i).1,decode (y i).2 (hy.1.1 i).2,hy.2.1 i⟩

theorem decode_cost (hy : y ∈ feasible p) (s : ℝ) :
    p.Balanced (table hy) ∧ p.B (table hy) = B p y ∧ p.A (table hy) ≤ A p y ∧
    p.J (table hy) + s * p.D (table hy) = cost p s y+s*(p.A (table hy)-A p y) := by
  have hx : readX (table hy) = X y := by
    funext i; simp only [readX,table,Mix.x,X,decode_p]
  have hz : readZ (table hy) = Z y := by
    funext i; simp only [readZ,table,Mix.z,Z,decode_q]
  have hb : p.B (table hy) = B p y := by
    simp only [Tiles.B,B,table,Mix.b,decode_p]
  refine ⟨?_,hb,?_,?_⟩
  · change (∑ i, (p.cell i).len * readX (table hy) i) = 0
    rw [hx]
    exact hy.2.2.1
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (add_le_add (decode_e _ (hy.1.1 i).1) (decode_e _ (hy.1.1 i).2))
      (p.cell i).pos.le
  · change p.mat (readX _) (readZ _) + _ = _
    rw [hx,hz,Tiles.D_eq,hb,cost]
    ring

theorem optimize (hn : Step n h) (he : s = grid_threshold n hn.nat) (hs : 1/50 < s) :
    ∃ y ∈ feasible (equal n hn.nat), cost (equal n hn.nat) s y ≤ 0 := by
  let p := equal n hn.nat
  obtain ⟨v,hv,_⟩ := seek hn le_rfl (hs.trans_eq he)
  obtain ⟨y,hy,hm⟩ := (compact p).exists_isMinOn ⟨_,encode_good hn hv⟩
    (cost_cont p s).continuousOn
  refine ⟨y,hy,?_⟩
  by_contra! hpos
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hs (show s-cost p s y/2 < s by
    change 0 < cost p s y at hpos;linarith))
  obtain ⟨w,hw,hu⟩ := seek hn ((le_max_left _ _).trans ht.le) (ht'.trans_eq he)
  have hh : cost p s y ≤ cost p s (enc w) := hm (encode_good hn hw)
  rw [encode_cost] at hh
  have hd : p.D w ≤ 2 := by
    rw [Tiles.D_eq,hw.norm]
    exact (show p.B w+p.B w ≤ 2 by have hx : p.B w ≤ 1 := hw.cap;linarith)
  change p.J w+t*p.D w < 0 at hu
  linarith only [hh,hu,(max_lt_iff.mp ht).2,mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht'.le)]

end Box

theorem winner (hn : Step n h) (he : s = grid_threshold n hn.nat) (hs : 1/50 < s) :
    ∃ w, Champion (equal n hn.nat) s w := by
  obtain ⟨y,hy,hm⟩ := Box.optimize hn he hs
  obtain ⟨hb,hv,ha,hk⟩ := Box.decode_cost hy s
  have ht := ((grid_cutoff hn.nat s).2 he.ge).2
  have hp := ht _ hb
  have h0 : 0 < s := by linarith
  have hh : (equal n hn.nat).A (Box.table hy) = Box.A (equal n hn.nat) y := by
    refine ha.eq_or_lt.resolve_right fun hh => ?_
    linarith only [hm,hp,hk,mul_neg_of_pos_of_neg h0 (sub_neg.mpr hh)]
  rw [hh,sub_self,mul_zero,add_zero] at hk
  refine ⟨Box.table hy,⟨⟨hb,hh.trans (hy.2.2.2.1.trans hv.symm),le_trans ?_ hv.ge,?_⟩,
    le_antisymm (hk.trans_le hm) hp,ht,hs.le,?_⟩⟩
  · exact hy.2.2.2.2.1
  · exact hv.trans_le hy.2.2.2.2.2
  · exact he.trans_le (((grid_cutoff hn.nat _).1
      (grid_threshold_safe hn.nat)).trans (threshold_basic.trans (by norm_num)))

end Impact.Floor
