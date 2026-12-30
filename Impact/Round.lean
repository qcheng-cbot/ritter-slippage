import Impact.Table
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
