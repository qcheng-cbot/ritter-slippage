import Impact.Floor.Bounds
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix}

theorem Station.buy_bound (hw : Station h s g L w) (i : Fin n) (hd : 0 < (w i).buy.d) :
    (w i).buy.z ≤ 10000 :=
  root_cap ((hw.min i).buy hd) (w i).buy.zn (hw.field i) (hw.qb i)

theorem Station.sell_bound (hw : Station h s g L w) (i : Fin n) (hd : 0 < (w i).sell.d) :
    (w i).sell.z ≤ 10000 := by
  have hh := ((hw.min i).sell hd).reverse
  rw [neg_neg] at hh
  exact root_cap hh (w i).sell.zn (by rw [abs_neg];exact hw.field i) (by rw [abs_neg];exact hw.qb i)

theorem budget (v : Side) (hd : v.d ≤ 1) (hs : 0 < v.d → v.z ≤ 10000) :
    v.p ≤ 100000000 ∧ v.q ≤ 10000 ∧ v.e ≤ 10000000000000000*v.d := by
  rcases v.dn.eq_or_lt with he|hp
  · simp [Side.p,Side.q,Side.e,←he]
  have hu := hs hp
  unfold Side.p Side.q Side.e
  refine ⟨(mul_le_of_le_one_left (sq_nonneg _) hd).trans
    ((pow_le_pow_left₀ v.zn hu 2).trans (by norm_num)),
    (mul_le_of_le_one_left v.zn hd).trans hu,?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ v.zn hu 4).trans (by norm_num)) hp.le

theorem Station.x (hw : Station h s g L w) (i : Fin n) :
    |readX w i| ≤ 100000000 := by
  rw [readX,Mix.x,abs_le]
  have hb := (budget _ (w i).buy_le (hw.buy_bound i)).1
  have hs := (budget _ (w i).sell_le (hw.sell_bound i)).1
  constructor <;> linarith only [hb,hs,(w i).sell.pn,(w i).buy.pn]

theorem Station.z (hw : Station h s g L w) (i : Fin n) :
    |readZ w i| ≤ 10000 := by
  rw [readZ,Mix.z,abs_le]
  have hb := (budget _ (w i).buy_le (hw.buy_bound i)).2.1
  have hs := (budget _ (w i).sell_le (hw.sell_bound i)).2.1
  constructor <;> linarith only [hb,hs,(w i).sell.qn,(w i).buy.qn]

theorem Station.a (hw : Station h s g L w) (i : Fin n) :
    (w i).a ≤ 10000000000000000 := by
  have hb := (budget _ (w i).buy_le (hw.buy_bound i)).2.2
  have hs := (budget _ (w i).sell_le (hw.sell_bound i)).2.2
  unfold Mix.a
  linarith only [hb,hs,(w i).space]

end Impact.Floor
