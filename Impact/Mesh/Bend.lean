import Impact.Mesh.Weight
/-! Averaging the two ways to merge pairs produces a second difference.
The coefficient at distance one needs the contribution at distance -1. -/
noncomputable section
open Set MeasureTheory
namespace Impact.Mesh
variable {j : ℤ} {x y : ℝ}

theorem G_mul (hx : 0 ≤ x) (hy : 0 ≤ y) : G (x*y) = G x * G y := by
  unfold G
  rw [posPow_of_nonneg _ hx,posPow_of_nonneg _ hy,
    posPow_of_nonneg _ (mul_nonneg hx hy),Real.mul_rpow hx hy]

theorem G_convex (hx : 0 < x) (hy : 0 < y) :
    2*G ((x+y)/2) ≤ G x + G y := by
  have hm : 0 ≤ (x+y)/2 := by positivity
  have e := G_anti (mul_pos hx hy) (show x*y ≤ (x+y)/2*((x+y)/2) by nlinarith [sq_nonneg (x-y)])
  rw [G_mul hx.le hy.le,G_mul hm hm] at e
  nlinarith only [G_nn x,G_nn y,G_nn ((x+y)/2),e,sq_nonneg (G x-G y)]

theorem bend (hj : 2 ≤ j) : 2*weight j ≤ weight (j-1)+weight (j+1) := by
  rw [weight_int,weight_int,weight_int,← Cell.mass_mul,
    ← Cell.mass_add _ (rowFee_cont _) (rowFee_cont _)]
  apply unit.mass_mono (by exact continuous_const.mul (rowFee_cont _))
    ((rowFee_cont _).add (rowFee_cont _))
  intro t ht
  unfold rowFee
  rw [← Cell.mass_mul,Cell.mass,Cell.mass,Cell.mass,← integral_add (G_intL _ _) (G_intL _ _)]
  apply setIntegral_mono_on ((G_intL _ _).const_mul _) ((G_intL _ _).add (G_intL _ _)) unit.meas
  intro u hu
  change 0 < t ∧ t ≤ 1 at ht
  change 0 < u ∧ u ≤ 1 at hu
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  push_cast
  have e := G_convex (show 0 < t+((j:ℝ)-1)-u by linarith)
    (show 0 < t+((j:ℝ)+1)-u by linarith)
  rw [show (t+(↑j-1)-u+(t+(↑j+1)-u))/2 = t+(j:ℝ)-u by ring] at e
  exact e

def aux (j : ℤ) : ℝ :=
  if j%2 = 0 then (weight (j-1) + 2*weight j + weight (j+1))/8 else weight j/2

def diff (j : ℤ) : ℝ := aux (j-1) - 2*aux j + aux (j+1)

theorem aux_nn (j : ℤ) : 0 ≤ aux j := by
  unfold aux
  split <;> linarith only [weight_nn (j-1), weight_nn j, weight_nn (j+1)]

theorem aux_le (j : ℤ) : aux j ≤ 1 := by
  unfold aux
  split <;> linarith only [weight_le (j-1), weight_le j, weight_le (j+1)]

theorem aux_even (j : ℤ) : aux (2*j) = ρ/2 * weight j := by
  rw [aux,if_pos (by omega),weight_split]
  ring

theorem aux_odd (j : ℤ) : aux (2*j+1) = weight (2*j+1)/2 := by
  rw [aux,if_neg (by omega)]

theorem diff_even (j : ℤ) : diff (2*j) = ρ*weight j-weight (2*j) := by
  rw [diff,aux_even,aux_odd,aux,if_neg (by omega)]
  linarith only [weight_split j]

theorem diff_odd (j : ℤ) :
    diff (2*j+1) = ρ/2*(weight j+weight (j+1))-weight (2*j+1) := by
  rw [diff,add_sub_cancel_right,show 2*j+1+1=2*(j+1) by ring,aux_even,aux_even,aux_odd]
  ring

theorem diff_nn (hj : 2 ≤ j) : 0 ≤ diff j := by
  unfold diff aux
  by_cases he : j%2 = 0
  · rw [if_pos he,if_neg (show (j-1)%2 ≠ 0 by omega),if_neg (show (j+1)%2 ≠ 0 by omega)]
    linarith only [bend hj]
  · rw [if_neg he,if_pos (show (j-1)%2 = 0 by omega),if_pos (show (j+1)%2 = 0 by omega),
      sub_add_cancel,add_sub_cancel_right]
    have hl := bend (j:=j-1) (by omega)
    have hr := bend (j:=j+1) (by omega)
    rw [sub_add_cancel] at hl
    rw [add_sub_cancel_right] at hr
    linarith only [bend hj,hl,hr]

theorem diff_start : 0 ≤ diff 1 + diff (-1) := by
  have h := diff_odd 0
  have h' := diff_odd (-1)
  norm_num [weight_zero (j:=-1) (by decide),weight_diag,weight_one] at h h'
  -- The bracket simplifies to twice the square of 1-ρ.
  linarith only [h,h',sq_nonneg (1-ρ)]

theorem diff_neg (hj : j < -1) : diff j = 0 := by
  have hn (k : ℤ) (hk : k < 0) : aux k = 0 := by
    unfold aux
    split
    · rw [weight_zero (by omega),weight_zero (by omega),weight_zero (by omega)]
      norm_num
    · rw [weight_zero hk,zero_div]
  rw [diff,hn _ (by omega),hn _ (by omega),hn _ (by omega)]
  ring

end Impact.Mesh
