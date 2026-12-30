import Impact.Weave.Gain
/-! One inequality pays for both the merging cost and variation between adjacent means. -/
noncomputable section
namespace Impact.Weave
open Mesh Phase Finset
variable {n N : ℕ} {h D : ℝ} {x z R : ℤ → ℝ}

theorem Tension.edge_fee (ht : Tension n h D x z) (hn : n ≤ N) (ha : tailWeight N ≤ 2*h) :
    -(tailWeight N * Weave.oddPart (corr h x z) 1) -
        2*(aux N-aux (N+1))*corr h x z 0 ≤ 6*(h*D) := by
  have hp := ht.track.step.pos
  have hv := ht.track.lags.skew 1 le_rfl
  have he := ht.track.lags.bound
  rw [Int.cast_one,one_mul] at hv
  have hr : rad h ≤ 1 := by
    rw [rad_eq hp.le]
    exact Real.rpow_le_one hp.le ht.track.step.le (by norm_num)
  have hv' : |Weave.oddPart (corr h x z) 1| ≤ D :=
    hv.trans ((mul_le_of_le_one_right scale_pos.le hr).trans ht.big)
  have hn' := ht.track.step.nat.trans hn
  have hm := (moments hn').2.1
  have h1 : aux N-aux (N+1) ≤ tailWeight N := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast hn'
    unfold tailWeight
    linarith only [aux_nn N,le_mul_of_one_le_left hm hN]
  have hc := mul_le_mul_of_nonneg_right ha (scale_pos.le.trans ht.big)
  have hu := mul_le_mul_of_nonneg_right h1 (scale_pos.le.trans ht.big)
  linarith only [hc,hu,mul_le_mul_of_nonneg_left (abs_le.mp hv').1 (hm.trans h1),
    mul_le_mul_of_nonneg_left (abs_le.mp (he.trans ht.big)).1 hm]

theorem Tension.one_fee (ht : Tension n h D x z) :
    (diff 1+diff (-1))*Weave.evenPart (corr h x z) 1 ≤
      1/50*Weave.evenPart (corr h x z) 1 + 4*(h*D) := by
  have he := ht.evenPart (j:=1) (by decide)
  rw [Int.cast_one,one_mul] at he
  have hu : diff 1+diff (-1)-1/50 ≤ 4 := by
    linarith only [(abs_le.mp (Mesh.diff_bound 1)).2,(abs_le.mp (Mesh.diff_bound (-1))).2]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr diff_gap),
    mul_le_mul_of_nonneg_right hu ht.nonneg]

theorem Tension.gain (ht : Tension n h D x z) :
    10400*(∑' j : ℤ, diff j*corr h x z j)+h*volumePower n x z 1 ≤ 200000*(h*D) := by
  obtain ⟨N,hN,ha⟩ := long_enough ht.track.step
  have hn := ht.track.step.nat.trans hN
  have hz : ∀ j ∉ Icc (-1:ℤ) N, diff j * corr h x z j = 0 := by
    intro j hj
    rw [mem_Icc] at hj
    by_cases h : j < -1
    · rw [diff_neg h,zero_mul]
    rw [ht.track.lags.van _ (by omega),mul_zero]
  rw [tsum_eq_sum hz]
  have hb := ht.chords (j:=1) (by decide)
  rw [Int.cast_one,one_mul] at hb
  have he : (N:ℤ) ≤ 2^N := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=N)).le
  linarith only [finite_decomp hn (corr h x z),ht.one_fee,ht.edge_fee hN ha,
    ht.residual_le hn he,hb,ht.nonneg]

theorem Tension.merge (ht : Tension n h D x z) :
    5200*(bill (2*h) (pair x 0) (pair z 0) + bill (2*h) (pair x (-1)) (pair z (-1)) -
      2*bill h x z) + h*rad h*volumePower n x z 1 ≤ 200000*(h*rad h)*D := by
  rw [join_bill ht.track.xp.short ht.track.zp.short]
  linarith only [mul_le_mul_of_nonneg_right ht.gain (rad_nn h)]

end Impact.Weave
