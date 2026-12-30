import Impact.Rank.Rail

/-! Rounding down the coefficients of the local polynomial, separately
in each quadrant. Both time endpoints share the same two signs. -/
noncomputable section
namespace Impact.Rank

def Ticket.L (t : Ticket) := (t.bias:ℝ)/priceScale
def Ticket.mu (t : Ticket) := (t.weight:ℝ)/priceScale
def Pay.fee (p : Pay) := (1:ℝ)/priceScale*(p.cash:ℝ)

variable {a b W c d h f g : ℝ} {v w : Site} {t : Ticket}

structure Bounds (a b : ℝ) (v w : Site) (t : Ticket) (W c d h f g : ℝ) : Prop where
  na : 0 ≤ a
  nb : 0 ≤ b
  unit : a+b=1
  tick : blend a b ((v.z:ℝ)^3) ((w.z:ℝ)^3) = cubeScale*W
  lift : Fits a b v.power w.power (fieldScale*c)
  resp : Fits a b v.impact w.impact (fieldScale*(W*c))
  level : blend a b v.level w.level ≤ fieldScale*d
  along : Fits a b (v.along t.side) (w.along t.side) (scale*fieldScale*h)
  first : Fits a b (weighted t.w v.basis).1 (weighted t.w w.basis).1
    (priceScale*fieldScale*(W*f))
  second : Fits a b (weighted t.w v.basis).2 (weighted t.w w.basis).2
    (priceScale*fieldScale*(W*g))

theorem div_down (ha : 0 ≤ a) (hb : 0 ≤ b) (l r d : ℤ) (hd : 0 < d) {y : ℝ}
    (he : blend a b l r ≤ d*y) :
    blend a b ((l/d:ℤ):ℝ) ((r/d:ℤ):ℝ) ≤ y := by
  have hl : (↑(l/d:ℤ):ℝ)*d ≤ l := by exact_mod_cast Int.ediv_mul_le l hd.ne'
  have hr : (↑(r/d:ℤ):ℝ)*d ≤ r := by exact_mod_cast Int.ediv_mul_le r hd.ne'
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by exact_mod_cast hd)
  unfold blend at *
  linarith only [he,mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left hr hb]

namespace Bounds
variable (p : Bounds a b v w t W c d h f g) (l r : ℕ) (i j : ℤ)
include p

theorem clock (s : ℤ) :
    blend a b ((s*(v.z:ℤ)^3/cubeScale : ℤ):ℝ)
      ((s*(w.z:ℤ)^3/cubeScale : ℤ):ℝ) ≤ s*W := by
  apply div_down p.na p.nb _ _ _ (by decide)
  have ht := p.tick
  unfold blend at *
  push_cast
  linarith only [congrArg ((s:ℝ)*·) ht]

theorem lead :
    blend a b (t.build v l i j).d (t.build w r i j).d ≤ priceScale*t.mult*W := by
  simpa only [Ticket.build,Int.cast_mul,Int.cast_natCast] using p.clock (priceScale*t.mult)

theorem a0 :
    blend a b (t.build v l i j).a0 (t.build w r i j).a0 ≤
      ((priceScale:ℝ)*t.mult+j*t.bias)*W := by
  simpa only [Ticket.build,Int.cast_mul,Int.cast_natCast,Int.cast_add] using
    p.clock (priceScale*t.mult+j*t.bias)

theorem a3 :
    blend a b (t.build v l i j).a3 (t.build w r i j).a3 ≤
      (i:ℝ)*j*(priceScale*t.mult:ℝ)*W := by
  simpa only [Ticket.build,Int.cast_mul,Int.cast_natCast] using
    p.clock (i*j*(priceScale*t.mult:ℤ))

theorem b0 :
    blend a b (t.build v l i j).b0 (t.build w r i j).b0 ≤ -(j:ℝ)*priceScale*(W*f) := by
  unfold Ticket.build
  apply div_down p.na p.nb _ _ _ (by decide)
  have hh := p.first (-j)
  push_cast at hh ⊢
  linarith only [hh]

theorem b5 :
    blend a b (t.build v l i j).b5 (t.build w r i j).b5 ≤
      -(i:ℝ)*j*priceScale*crossLoss*(W*c) := by
  unfold Ticket.build
  apply div_down p.na p.nb _ _ _ (by decide)
  have hh := p.resp (-(i*j))
  unfold blend at *
  push_cast at hh ⊢
  norm_num [crossLoss,cutInv,cutDen,cutNum,fieldScale,priceScale] at hh ⊢
  linarith only [hh]

theorem c3 :
    blend a b (t.build v l i j).c3 (t.build w r i j).c3 ≤ (i:ℝ)*priceScale*(W*g)/cutInv := by
  unfold Ticket.build
  apply div_down p.na p.nb _ _ _ (by decide)
  have hh := p.second i
  unfold blend at *
  push_cast
  norm_num [cutInv,cutDen,cutNum,fieldScale,priceScale] at hh ⊢
  linarith only [hh]

theorem c4 :
    blend a b (t.build v l i j).c4 (t.build w r i j).c4 ≤
      -(i:ℝ)*priceScale*(t.l+t.h:ℝ)*h := by
  unfold Ticket.build
  apply div_down p.na p.nb _ _ _ (by decide)
  have hh := p.along (-i)
  unfold blend at *
  push_cast at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ (t.l+t.h:ℝ)*priceScale by positivity)]

theorem c5 :
    blend a b (t.build v l i j).c5 (t.build w r i j).c5 ≤
      (i:ℝ)*t.weight*c := by
  unfold Ticket.build
  apply div_down p.na p.nb _ _ _ (by decide)
  have hh := p.lift (i*t.weight)
  push_cast at hh ⊢
  linarith only [hh]

theorem c8 :
    blend a b (t.build v l i j).c8 (t.build w r i j).c8 ≤
      priceScale*d := by
  unfold Ticket.build
  apply div_down p.na p.nb _ _ _ (by decide)
  have hh := p.level
  unfold blend at *
  push_cast
  norm_num [fieldScale,priceScale] at hh ⊢
  linarith only [hh]
end Bounds
end Impact.Rank
