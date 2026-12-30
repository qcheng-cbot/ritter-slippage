import Impact.Round
/-!
Perturbation bound and explicit finite approximation of the threshold.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


theorem total_W {ι : Type} [Fintype ι] (p : Grid ι) :
    (∑ i, ∑ j, W (p.cell i) (p.cell j)) = 16/21 := by
  simp only [p.sum_W_right,p.sum_W_left]
  norm_num [W,P,posPow,unit,Real.zero_rpow]

theorem change_J {ι : Type} [Fintype ι] (p : Grid ι) {w u : ι → Mix} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hx : ∀ i, |(w i).x| ≤ 1) (hz : ∀ i, |(u i).z| ≤ 1)
    (dx : ∀ i, |(u i).x - (w i).x| ≤ 2*δ)
    (dz : ∀ i, |(u i).z - (w i).z| ≤ 2*δ) :
    p.J u - p.J w ≤ 4*δ := by
  have hpair (i j : ι) : (u i).x * (u j).z - (w i).x * (w j).z ≤ 4*δ := by
    have h1 : ((u i).x - (w i).x) * (u j).z ≤ 2*δ := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hz j)).trans (dx _)
    have h2 : (w i).x * ((u j).z - (w j).z) ≤ 2*δ := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans (dz _)
    linarith
  have htotal : (∑ i, ∑ j, W (p.cell i) (p.cell j)) * (4*δ) ≤ 4*δ := by
    rw [total_W]
    linarith
  refine le_trans ?_ htotal
  simp only [Tiles.J,Tiles.mat,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [mul_assoc,mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left (hpair i j) (W_nn _ _)

namespace Net
variable {n M : ℕ} {δ : ℝ}

theorem side_approx {v v' : Fin n → Side} (hv : Pool v) (hv' : Pool v')
    (hd : (3*(n:ℝ)+5)*tick M ≤ δ^2) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (i : Fin n) :
    let w := side (pack M v hv) (pack M v' hv') i
    w.p ≤ (v i).p ∧ w.e ≤ (v i).e ∧
    |w.p - (v i).p| ≤ δ ∧ |w.q - (v i).q| ≤ δ ∧ w.q ≤ 1 := by
  let w := side (pack M v hv) (pack M v' hv') i
  obtain ⟨hp,he,hdp,hdq⟩ := rounded_side M hv hv' i
  have hp' : w.p ≤ (v i).p := hp
  refine ⟨hp,he,?_,?_,?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hp)]
    linarith only [hdp,hd,tick_pos M,mul_le_of_le_one_right h0 h1]
  · apply le_of_sq_le_sq _ h0
    rw [sq_abs]
    exact hdq.trans hd
  · have hh := mul_le_mul_of_nonneg_right
      (show w.d ≤ 1 + tick M from (time_bounds M hv i).2.trans (add_le_add_right (hv.dur i) _)) w.pn
    have hu := quota_upper M hv i
    have hw : w.p ≤ (1-2*tick M)*(v i).p := by
      rw [show w.p = _ from side_p _ _ _]
      exact (mul_le_of_le_one_right (quota_nn _ _) (total_le M hv')).trans hu
    have h2 : w.p ≤ 1 - 2*tick M := hw.trans (mul_le_of_le_one_right (by
      have hh' : (2:ℝ)*tick M ≤ 1 := by unfold tick;field_simp;linarith
      exact sub_nonneg.mpr hh') (hv.vol i))
    have h3 := mul_le_mul_of_nonneg_left h2 (add_nonneg zero_le_one (tick_pos M).le)
    change w.q ≤ 1
    nlinarith [w.q_sq,tick_pos M]

def count (a : SideCode n M) := ∑ i, (a.1 i).val
theorem pack_fits {v : Fin n → Side} (M : ℕ) (hv : Pool v) :
    count (pack M v hv) ≤ M := by
  suffices ((count (pack M v hv):ℕ):ℝ) ≤ (M:ℝ) by exact_mod_cast this
  rw [count,Nat.cast_sum]
  calc
    _ ≤ ∑ i, (M:ℝ)*(v i).p := Finset.sum_le_sum (fun i _ => Nat.floor_le
      (mul_nonneg (Nat.cast_nonneg _) (v i).pn))
    _ = _ := by rw [← Finset.mul_sum,hv.mass,mul_one]

theorem packed (hn : 0 < n) {w : Fin n → Mix} (hw : Normal w)
    (hd : (3*(n:ℝ)+5)*tick M ≤ δ^2) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ c : Code n M, ∃ hc : Valid c,
      count c.1 ≤ M ∧ count c.2 ≤ M ∧
      let u := book c hc
      (equal n hn).A u ≤ (equal n hn).A w ∧
      (equal n hn).B u ≤ (equal n hn).B w ∧
      (equal n hn).J u - (equal n hn).J w ≤ 4*δ := by
  let l := fun i => (w i).buy
  let r := fun i => (w i).sell
  have hl : Pool l := ⟨hw.1,fun i => (w i).buy_le⟩
  have hr : Pool r := ⟨hw.2,fun i => (w i).sell_le⟩
  let c : Code n M := (pack M l hl,pack M r hr)
  have hc : Valid c := fun i => floor_pair M (l i).dn (r i).dn (w i).space
  let u := book c hc
  have L (i : Fin n) : (u i).buy.p ≤ (w i).buy.p ∧ (u i).buy.e ≤ (w i).buy.e ∧
      |(u i).buy.p - (w i).buy.p| ≤ δ ∧ |(u i).buy.q - (w i).buy.q| ≤ δ ∧ (u i).buy.q ≤ 1 :=
    side_approx hl hr hd h0 h1 i
  have R (i : Fin n) : (u i).sell.p ≤ (w i).sell.p ∧ (u i).sell.e ≤ (w i).sell.e ∧
      |(u i).sell.p - (w i).sell.p| ≤ δ ∧ |(u i).sell.q - (w i).sell.q| ≤ δ ∧ (u i).sell.q ≤ 1 :=
    side_approx hr hl hd h0 h1 i
  refine ⟨c,hc,pack_fits M hl,pack_fits M hr,?_,?_,change_J _ h0 ?_ ?_ ?_ ?_⟩
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add (L i).2.1 (R i).2.1) (Cell.pos _).le
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (add_le_add (L i).1 (R i).1) (Cell.pos _).le
  · intro i
    apply abs_le.mpr
    change -1 ≤ (l i).p-(r i).p ∧ (l i).p-(r i).p ≤ 1
    constructor <;> linarith [(l i).pn,(r i).pn,hl.vol i,hr.vol i]
  · intro i
    apply abs_le.mpr
    unfold Mix.z
    constructor <;> linarith [(u i).buy.qn,(u i).sell.qn,(L i).2.2.2.2,(R i).2.2.2.2]
  · intro i
    apply abs_le.mpr
    unfold Mix.x
    constructor <;> linarith only [abs_le.mp (L i).2.2.1,abs_le.mp (R i).2.2.1]
  · intro i
    apply abs_le.mpr
    unfold Mix.z
    constructor <;> linarith only [abs_le.mp (L i).2.2.2.1,abs_le.mp (R i).2.2.2.1]

theorem approximant (hn : 0 < n) {w : Fin n → Mix} (hw : Normal w)
    (hd : (3*(n:ℝ)+5)*tick M ≤ δ^2) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∃ u : Fin n → Mix,
      (equal n hn).price u ≤ table n M hn ∧
      (equal n hn).A u ≤ (equal n hn).A w ∧
      (equal n hn).B u ≤ (equal n hn).B w ∧
      (equal n hn).J u - (equal n hn).J w ≤ 4*δ := by
  obtain ⟨c,hc,_,_,h⟩ := packed hn hw hd h0 h1
  exact ⟨book c hc,price_le_table hn c hc,h⟩

def size (n : ℕ) := 16*n^7

theorem resolution (hn : 0 < n) : (3*(n:ℝ)+5)*tick (size n) ≤ (1/(n:ℝ)^3)^2 := by
  have h0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold tick size
  push_cast
  field_simp
  linarith [mul_le_mul_of_nonneg_right h0 (pow_nonneg hp.le 6),pow_pos hp 7]

def sample (n : ℕ) (hn : 0 < n) := table n (size n) hn

theorem upper (n : ℕ) (hn : 0 < n) :
    Safe (sample n hn + 1/(n:ℝ) + F (2*(1/(n:ℝ)))) := by
  have ht : 0 ≤ sample n hn := table_nn _ _ _
  apply normalized_upper hn (add_nonneg ht (by positivity))
  intro w hw k hk
  have hδ : 1/(n:ℝ)^3 ≤ 1 := by
    have h0 : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_self zero_le_one (one_le_pow₀ h0)
  obtain ⟨u,hu,hA,hB,hJ⟩ := approximant hn hw (resolution hn) (by positivity) hδ
  have hcost := (equal n hn).price_bound u hu k hk
  have hh := normal_scale hn hw k
  unfold sample at *
  linarith only [hh,hcost,mul_le_mul_of_nonneg_left hJ hk,
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA (sq_nonneg k)) hB) ht]

theorem enclosure (n : ℕ) (hn : 0 < n) :
    sample n hn ≤ threshold ∧
    threshold ≤ sample n hn + 1/(n:ℝ) + 4/3 * (2/(n:ℝ))^(3/4:ℝ) := by
  refine ⟨table_le _ _ _,?_⟩
  have hh := threshold_le (upper n hn)
  rwa [F,posPow_of_nonneg _ (by positivity),← mul_div_assoc,mul_one] at hh

end Net
end Impact
