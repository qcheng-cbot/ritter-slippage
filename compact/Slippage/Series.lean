import Slippage.Scores

/- 25  Impact.Round -/
section
/-!
Rounding lemmas for unsigned moment triples. A spare tick is assigned
to each duration. Scaling down the volumes before rounding guarantees
that even the quadratic charge cannot rise.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Net

variable {n M : ℕ} {v : Fin n → Side}

structure Pool (v : Fin n → Side) : Prop where
  mass : ∑ i, (v i).p = 1
  dur : ∀ i, (v i).d ≤ 1

theorem Pool.vol (hv : Pool v) (i : Fin n) : (v i).p ≤ 1 :=
  (Finset.single_le_sum (fun j _ => (v j).pn) (Finset.mem_univ i)).trans_eq hv.mass

theorem Pool.sig (hv : Pool v) (i : Fin n) : (v i).q ≤ 1 := by
  have he : (v i).q ^ 2 ≤ 1 := by
    rw [Side.q_sq]
    exact (mul_le_of_le_one_left (v i).pn (hv.dur i)).trans (hv.vol i)
  nlinarith

def digit (M : ℕ) (x : ℝ) (h : x ≤ 1) : Fin (M+1) :=
  ⟨⌊(M:ℝ)*x⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) h))⟩

def pack (M : ℕ) (v : Fin n → Side) (hv : Pool v) : SideCode n M :=
  (fun i => digit M (v i).p (hv.vol i), fun i => digit M (v i).d (hv.dur i))

theorem floor_pair (M : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ 1) :
    ⌊(M:ℝ)*x⌋₊ + ⌊(M:ℝ)*y⌋₊ ≤ M := by
  have hh := add_le_add (Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hx))
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) hy))
  rw [← mul_add] at hh
  exact_mod_cast hh.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h)

theorem raw_bounds (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (↑⌊(M:ℝ)*x⌋₊ : ℝ) * tick M ≤ (1-2*tick M)*x ∧
    (1-2*tick M)*x ≤ (↑⌊(M:ℝ)*x⌋₊ + (1:ℝ)) * tick M := by
  have hh : 1 - 2*tick M = (M:ℝ) * tick M := by
    unfold tick
    field_simp
    ring
  rw [hh,mul_right_comm (M:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (tick_pos M).le,
    mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (tick_pos M).le⟩

theorem quota_upper (M : ℕ) (hv : Pool v) (i : Fin n) :
    quota (pack M v hv) i ≤ (1-2*tick M)*(v i).p := (raw_bounds M (v i).pn).1

theorem quota_vol (M : ℕ) (hv : Pool v) (i : Fin n) :
    quota (pack M v hv) i ≤ (v i).p := (quota_upper M hv i).trans
  (mul_le_of_le_one_left (v i).pn (by linarith [tick_pos M]))

theorem quota_err (M : ℕ) (hv : Pool v) (i : Fin n) :
    (v i).p - quota (pack M v hv) i ≤ 3*tick M := by
  change (v i).p - (↑⌊(M:ℝ)*(v i).p⌋₊ : ℝ) * tick M ≤ _
  linarith only [(raw_bounds M (v i).pn).2, mul_le_of_le_one_right (tick_pos M).le (hv.vol i)]

theorem total_le (M : ℕ) (hv : Pool v) : total (pack M v hv) ≤ 1 :=
  (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => quota_vol M hv i)).trans_eq hv.mass

theorem total_err (M : ℕ) (hv : Pool v) :
    1 - total (pack M v hv) ≤ (n:ℝ) * (3*tick M) := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => quota_err M hv i)
  simpa only [Finset.sum_sub_distrib,hv.mass,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] using hh

theorem time_bounds (M : ℕ) (hv : Pool v) (i : Fin n) :
    (1-2*tick M)*(v i).d ≤ time (pack M v hv) i ∧
    time (pack M v hv) i ≤ (v i).d + tick M := by
  refine ⟨(raw_bounds M (v i).dn).2,?_⟩
  change (↑⌊(M:ℝ)*(v i).d⌋₊ + (1:ℝ)) * tick M ≤ _
  linarith only [(raw_bounds M (v i).dn).1,mul_nonneg (tick_pos M).le (v i).dn]

variable {v' : Fin n → Side}

theorem rounded_side (M : ℕ) (hv : Pool v) (hv' : Pool v') (i : Fin n) :
    let w := side (pack M v hv) (pack M v' hv') i
    w.p ≤ (v i).p ∧ w.e ≤ (v i).e ∧
    (v i).p - w.p ≤ (3*(n:ℝ)+3)*tick M ∧
    (w.q - (v i).q)^2 ≤ (3*(n:ℝ)+5)*tick M := by
  let a := pack M v hv
  let b := pack M v' hv'
  let w := side a b i
  let u := v i
  have wp : w.p = quota a i * total b := side_p _ _ _
  have hd : (1-2*tick M)*u.d ≤ w.d ∧ w.d ≤ u.d + tick M := time_bounds M hv i
  have hc : w.p ≤ quota a i := wp.le.trans
    (mul_le_of_le_one_right (quota_nn a i) (total_le M hv'))
  have hp : w.p ≤ u.p := hc.trans (quota_vol M hv i)
  have he : w.e ≤ u.e := by
    apply le_of_mul_le_mul_left _ (show 0 < w.d from time_pos _ _)
    rw [← w.p_sq,pow_two]
    calc
      w.p * w.p ≤ ((1-2*tick M)*u.p) * u.p :=
        mul_le_mul (hc.trans (quota_upper M hv i)) hp w.pn (w.pn.trans (hc.trans (quota_upper M hv i)))
      _ = ((1-2*tick M)*u.d) * u.e := by rw [mul_assoc,← pow_two,u.p_sq,mul_assoc]
      _ ≤ w.d * u.e := mul_le_mul_of_nonneg_right hd.1 u.en
  have herr : u.p - w.p ≤ (3*(n:ℝ)+3)*tick M := by
    have h0 : 0 ≤ 1 - total b := sub_nonneg.mpr (total_le M hv')
    have h1 : quota a i * (1 - total b) ≤ 1 - total b :=
      mul_le_of_le_one_left h0 ((quota_vol M hv i).trans (hv.vol i))
    have h2 : u.p - quota a i ≤ 3*tick M := quota_err M hv i
    have h3 : 1-total b ≤ (n:ℝ)*(3*tick M) := total_err M hv'
    rw [wp]
    linarith only [h1,h2,h3]
  refine ⟨hp,he,herr,?_⟩
  change (w.q - u.q)^2 ≤ _
  have ht := tick_pos M
  have h0 : 0 ≤ u.p-w.p := sub_nonneg.mpr hp
  have hu : u.d ≤ 1 := hv.dur i
  have hw : w.p ≤ 1 := hp.trans (hv.vol i)
  rcases le_total w.q u.q with hq|hq
  · have h1 := mul_le_of_le_one_right h0 hu
    have h2 : (u.d-w.d)*w.p ≤ 2*tick M := by
      have h' : u.d-w.d ≤ 2*tick M := by linarith [hd.1,mul_le_of_le_one_right ht.le hu]
      exact (mul_le_mul_of_nonneg_right h' w.pn).trans
        (mul_le_of_le_one_right (by positivity) hw)
    linarith only [h1,h2,herr,u.q_sq,w.q_sq,mul_nonneg w.qn (sub_nonneg.mpr hq)]
  · have h1 := mul_nonneg u.dn h0
    have h2 : (w.d-u.d)*w.p ≤ tick M :=
      (mul_le_mul_of_nonneg_right (by linarith [hd.2] : w.d-u.d ≤ tick M) w.pn).trans
        (mul_le_of_le_one_right ht.le hw)
    linarith only [h1,h2,u.q_sq,w.q_sq,mul_nonneg u.qn (sub_nonneg.mpr hq),
      ht, mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht.le]

end Net
end Impact
end
end

/- 26  Impact.Approximate -/
section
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
end
end

/- 27  Impact.Series -/
section
/-!
An exact rational series with a uniform geometric tail estimate.
No optimization over real variables occurs in the definition of term.
-/
namespace Impact.Series
open Filter Topology
open Net Numeric

def estimate (k : ℕ) : ℚ :=
  let n := 16^k
  let p := 6*8^k
  algorithm n (16*n^7) p - 1/(p:ℚ)

def partialValue : ℕ → ℚ
  | 0 => 0
  | k+1 => max (partialValue k) (estimate k)
def term (k : ℕ) : ℚ := partialValue (k+1) - partialValue k

noncomputable section
theorem pow_34 : (16:ℝ)^(3/4:ℝ) = 8 := by
  have he : ((16:ℝ)^(3/4:ℝ))^4 = (8:ℝ)^4 := by
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (3/4:ℝ) * ↑(4:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  exact (pow_left_inj₀ (by positivity) (by norm_num) (by decide : 4 ≠ 0)).mp he

theorem ratio (k : ℕ) : ((16:ℝ)^k)^(3/4:ℝ) = (8:ℝ)^k := by
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num),pow_34]

theorem mesh_cost (k : ℕ) :
    1/(16:ℝ)^k + 4/3 * (2/(16:ℝ)^k)^(3/4:ℝ) ≤ 11/3 * (1/8:ℝ)^k := by
  rw [Real.div_rpow (by norm_num) (by positivity),ratio]
  have ht : (2:ℝ)^(3/4:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (3/4:ℝ) ≤ 1)
  have ha : 1/(16:ℝ)^k ≤ (1/8:ℝ)^k := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
  have hb : (2:ℝ)^(3/4:ℝ)/8^k ≤ 2*(1/8:ℝ)^k := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right ht (by positivity)
  linarith only [ha,hb]

theorem estimate_bounds (k : ℕ) :
    (estimate k:ℝ) ≤ threshold ∧ threshold ≤ (estimate k:ℝ) + 4 * (1/8:ℝ)^k := by
  have hn : 0 < (16:ℕ)^k := by positivity
  have ht := algorithm_good _ (size (16^k)) hn (6*8^k) (by positivity)
  have ⟨hl,hu⟩ := enclosure _ hn
  unfold sample at hl hu
  push_cast at ht hu
  have hp : 1/((6:ℝ)*8^k) = 1/6*(1/8:ℝ)^k := by rw [div_pow,one_pow];ring
  rw [hp] at ht
  unfold estimate
  dsimp only
  rw [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  push_cast
  rw [hp]
  unfold size at hl hu ht
  constructor <;> linarith only [hl,hu,abs_le.mp ht,mesh_cost k]

theorem partial_le (k : ℕ) : (partialValue k:ℝ) ≤ threshold := by
  induction k with
  | zero => simpa [partialValue] using threshold_nn
  | succ k ih =>
    rw [partialValue,Rat.cast_max]
    exact max_le ih (estimate_bounds k).1

theorem tail (k : ℕ) :
    0 ≤ threshold - (partialValue (k+1):ℝ) ∧
    threshold - (partialValue (k+1):ℝ) ≤ 4 * (1/8:ℝ)^k := by
  refine ⟨sub_nonneg.mpr (partial_le _),?_⟩
  rw [partialValue,Rat.cast_max]
  linarith only [(estimate_bounds k).2,le_max_right (partialValue k:ℝ) (estimate k:ℝ)]

theorem limit : Tendsto (fun k => (partialValue k:ℝ)) atTop (𝓝 threshold) := by
  apply (tendsto_add_atTop_iff_nat 1).1
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/8:ℝ)) (by norm_num) (by norm_num)
  have hu : Tendsto (fun k => 4*(1/8:ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 4
  have he := squeeze_zero (fun k => (tail k).1) (fun k => (tail k).2) hu
  simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x:=threshold)).sub he

theorem term_nn (k : ℕ) : 0 ≤ (term k:ℝ) := by
  rw [term,partialValue,Rat.cast_sub,Rat.cast_max]
  exact sub_nonneg.mpr (le_max_left _ _)

theorem finite_sum (n : ℕ) : ∑ k ∈ Finset.range n, (term k:ℝ) = (partialValue n:ℝ) := by
  simp only [term,Rat.cast_sub]
  rw [Finset.sum_range_sub (fun i => (partialValue i:ℝ)),partialValue,Rat.cast_zero,sub_zero]

theorem exact_series : HasSum (fun k => (term k:ℝ)) threshold := by
  rw [hasSum_iff_tendsto_nat_of_nonneg term_nn]
  simp only [finite_sum]
  exact limit

/-- Exact no-manipulation criterion with computable rational coefficients. -/
theorem solution (s : ℝ) : RitterSafe s ↔ (∑' k, (term k:ℝ)) ≤ s := by
  rw [exact_series.tsum_eq,exact_cut]

theorem finite_test (s : ℝ) : RitterSafe s ↔ ∀ n, (partialValue n:ℝ) ≤ s := by
  rw [exact_cut]
  exact ⟨fun h n => (partial_le n).trans h, fun h => le_of_tendsto' limit h⟩

end
end Impact.Series
end

