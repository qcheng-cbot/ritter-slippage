import Impact.Mesh.Merge
/-! Exact two-alignment identity and its consequence for the energy. -/
noncomputable section
namespace Impact.Mesh
open Phase
variable {x z R : ℤ → ℝ} {h : ℝ} {n : ℕ}

theorem fee_even (R : ℤ → ℝ) :
    (∑' i : ℤ, (diff (2*i)+weight (2*i))*R (2*i)) =
    ρ/2 * ∑' i : ℤ, weight i * (2*R (2*i)) := by
  rw [←tsum_mul_left]
  apply tsum_congr
  intro i
  rw [diff_even]
  ring

theorem fee_odd (hR : Short R) :
    (∑' i : ℤ, (diff (2*i+1)+weight (2*i+1))*R (2*i+1)) =
    ρ/2 * ∑' i : ℤ, weight i * (R (2*i-1)+R (2*i+1)) := by
  have ha : Summable (fun i => weight i * R (2*i+1)) :=
    ((hR.dbl 1).left _).sum
  have hb : Summable (fun i => weight (i+1) * R (2*i+1)) :=
    ((hR.dbl 1).left _).sum
  have hc : Summable (fun i => weight i * R (2*i-1)) :=
    ((hR.dbl (-1)).left _).sum
  have he (i : ℤ) : (diff (2*i+1)+weight (2*i+1))*R (2*i+1) =
      ρ/2 * (weight (i+1)*R (2*i+1)+weight i*R (2*i+1)) := by
    rw [diff_odd]
    ring
  simp_rw [he]
  rw [tsum_mul_left,hb.tsum_add ha]
  have ht : (∑' i : ℤ, weight (i+1)*R (2*i+1)) = ∑' i : ℤ, weight i*R (2*i-1) := by
    rw [←trans_sum (fun i => weight i*R (2*i-1)) 1]
    apply tsum_congr
    intro i
    rw [show 2*(i+1)-1=2*i+1 by ring]
  simp_rw [ht,mul_add (weight _)]
  rw [hc.tsum_add ha]

theorem join_weights (hR : Short R) :
    (∑' j, diff j * R j) + (∑' j, weight j * R j) =
    ρ/2 * ∑' j : ℤ, weight j * (2*R (2*j)+R (2*j-1)+R (2*j+1)) := by
  rw [← (hR.left diff).sum.tsum_add (hR.left weight).sum]
  simp_rw [← add_mul (diff _) (weight _)]
  rw [split_sum (hR.left (fun i => diff i + weight i)),fee_even R,fee_odd hR,←mul_add]
  have h1 : Summable (fun i => weight i * (2*R (2*i))) :=
    ((hR.even.left (fun _ => 2)).left _).sum
  have h2 : Summable (fun i => weight i * (R (2*i-1)+R (2*i+1))) :=
    (((hR.dbl (-1)).add (hR.dbl 1)).left _).sum
  rw [←h1.tsum_add h2]
  congr 1
  apply tsum_congr
  intro i
  ring

theorem join_bill (hx : Short x) (hz : Short z) (h : ℝ) :
    bill (2*h) (pair x 0) (pair z 0) + bill (2*h) (pair x (-1)) (pair z (-1)) =
    2*rad h * (∑' j, diff j * corr h x z j) + 2*bill h x z := by
  let R := corr h x z
  have he (j : ℤ) :
      weight j*corr (2*h) (pair x 0) (pair z 0) j +
      weight j*corr (2*h) (pair x (-1)) (pair z (-1)) j =
      (1/2)*(weight j * (2*R (2*j)+R (2*j-1)+R (2*j+1))) := by
    rw [←mul_add,merged hz]
    unfold R
    ring
  have hm (k : ℤ) := (((hx.pair k).corr (hz.pair k) (2*h)).left weight).sum
  unfold bill
  rw [←mul_add,←(hm 0).tsum_add (hm (-1)),rad_mul]
  simp_rw [he]
  rw [tsum_mul_left]
  have hw := join_weights (hx.corr hz h)
  unfold ρ at hw
  unfold R
  linarith only [congrArg (fun t => 2*rad h*t) hw]

theorem pair_gain (hx : Packed n x) (hz : Packed n z) (hn : Step n h)
    (hl : Lags n h (corr h x z)) :
    bill (2*h) (pair x 0) (pair z 0) + bill (2*h) (pair x (-1)) (pair z (-1)) ≤
      2*bill h x z + 16*scale*(rad h)^2 := by
  rw [join_bill hx.short hz.short]
  linarith only [mul_le_mul_of_nonneg_left (hl.gain hn) (rad_nn h)]

end Impact.Mesh
