import Impact.Floor.Stationary
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice
variable {n : ℕ} {h s g L : ℝ} {w : Fin n → Mix}
variable {y q r d : ℝ}

theorem arm (v : Side) (hd : v.d ≤ 1) (he : d^2 ≤ v.p) (hp : 0 < d) :
    0 < v.d ∧ d ≤ v.z := by
  have ha := hp.trans_le (show d ≤ v.z from
    (pow_le_pow_iff_left₀ hp.le v.zn (by decide : 2≠0)).mp
      (he.trans (mul_le_of_le_one_left (sq_nonneg _) hd)))
  refine ⟨?_,(pow_le_pow_iff_left₀ hp.le ha.le (by decide : 2≠0)).mp
      (he.trans (mul_le_of_le_one_left (sq_nonneg _) hd))⟩
  exact pos_of_mul_pos_left ((sq_pos_of_pos hp).trans_le he) (sq_nonneg _)

theorem field_cap (hw : Wins y q r) (hb : |q| ≤ 150) (hr : 1/1000 ≤ r) :
    y ≤ 100000 := by
  have hr' : 0 < r := by linarith
  have he := hw.cubic
  rw [abs_of_pos hr'] at he
  by_contra! ht
  linarith only [he,mul_pos Ritter.strict_pos
    (by positivity : 0 < 4*r^3+2*r), (abs_le.mp hb).1,
    mul_le_mul hr ht.le (by norm_num) hr'.le]

theorem volume_witness (p : Grid (Fin n)) (u : Fin n → ℝ)
    (hv : 1/80000 ≤ ∑ i, (p.cell i).len*u i) :
    ∃ i, (1/1000:ℝ)^2 ≤ u i := by
  by_contra! he
  have hh : ∑ i, (p.cell i).len*u i ≤ ∑ i, (p.cell i).len*(1/1000)^2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i).le (p.cell i).pos.le
  rw [←Finset.sum_mul,p.sum_len,unit_len] at hh
  linarith only [hh,hv]

theorem Station.dual (hw : Station h s g L w) : |L| ≤ 101000 := by
  let p := equal n hw.step.nat
  have he : (∑ i, (p.cell i).len*((w i).buy.p-(w i).sell.p)) = 0 := hw.champ.bal
  have hf : 1/40000 ≤ ∑ i, (p.cell i).len*((w i).buy.p+(w i).sell.p) := hw.champ.size
  simp only [mul_sub,Finset.sum_sub_distrib] at he
  simp only [mul_add,Finset.sum_add_distrib] at hf
  obtain ⟨i,hi⟩ := volume_witness p (fun i => (w i).buy.p) (by linarith only [he,hf])
  obtain ⟨j,hj⟩ := volume_witness p (fun j => (w j).sell.p) (by linarith only [he,hf])
  have hu := arm _ (w i).buy_le hi (by norm_num)
  have hv := arm _ (w j).sell_le hj (by norm_num)
  apply abs_le.mpr
  constructor
  · have hc := ((hw.min j).sell hv.1).reverse
    rw [neg_neg] at hc
    have hk := field_cap hc (by rw [abs_neg];exact hw.qb j) hv.2
    linarith only [hk,(abs_le.mp (hw.yb j)).2]
  · linarith only [field_cap ((hw.min i).buy hu.1) (hw.qb i) hu.2,(abs_le.mp (hw.yb i)).1]

theorem Station.field (hw : Station h s g L w) (i : Fin n) : |Y h g L w i| ≤ 102000 := by
  rw [←sub_add_cancel (Y h g L w i) L]
  exact (abs_add_le _ _).trans ((add_le_add (hw.yb i) hw.dual).trans (by norm_num))

theorem root_cap (hw : Wins y q r) (hr : 0 ≤ r) (ha : |y| ≤ 102000)
    (hb : |q| ≤ 150) : r ≤ 10000 := by
  by_contra! hh
  have he := hw.cubic
  rw [abs_of_nonneg hr] at he
  have h1 : 1/50 ≤ threshold := by linarith only [Illustration.lower]
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4*r^3+2*r by positivity)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh.le 2) hr
  linarith only [h2,h3,he,hh,mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hr,(abs_le.mp hb).1]

end Impact.Floor
