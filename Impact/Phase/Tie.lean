import Impact.Phase.Representative
import Impact.Clock.Price
/-! Two opposite, nonzero minimizers at one price must have very
different sizes. This bound uses the exact two slippage powers. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

def slope : ℝ := 2+Real.sqrt 3
def majority : ℝ := 1/2+Real.sqrt 3/4

structure Tie (y q a b : ℝ) : Prop where
  apos : 0 < a
  bpos : 0 < b
  plus : Wins y q a
  minus : Wins y q (-b)

variable {a b y q p : ℝ}

theorem Tie.symm (h : Tie y q a b) : Tie (-y) (-q) b a :=
  ⟨h.bpos,h.apos,by simpa using h.minus.reverse,h.plus.reverse⟩

theorem Tie.price (h : Tie y q a b) : q = 2*threshold*(a-b)*(a^2+b^2) := by
  have hv := le_antisymm (h.plus (-b)) (h.minus a)
  rw [Clock.value_at h.plus,Clock.value_at h.minus] at hv
  apply mul_left_cancel₀ (add_pos h.apos h.bpos).ne'
  linarith only [hv]

theorem Tie.relation (h : Tie y q a b) :
    (a^2+b^2-4*a*b)*(a^2+b^2) = 2*a*b := by
  have ha := h.plus.cubic
  have hb := h.minus.cubic
  rw [abs_of_pos h.apos,h.price] at ha
  rw [abs_neg,abs_of_pos h.bpos,h.price] at hb
  apply mul_left_cancel₀ Ritter.strict_pos.ne'
  linarith only [congrArg (fun z => b*z) ha,congrArg (fun z => a*z) hb]

theorem Tie.gap (h : Tie y q a b) : 4*a*b < a^2+b^2 := by
  have ha := h.apos;have hb := h.bpos
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (show 0 ≤ a^2+b^2 by positivity)
  rw [h.relation];positivity

theorem Tie.ratio (h : Tie y q a b) (hq : q < 0) : slope*a < b := by
  have ha := h.apos;have hb := h.bpos;have hs := Ritter.strict_pos
  have he : a < b := by
    by_contra! hi
    exact hq.not_ge (h.price.symm ▸ mul_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr hi)) (by positivity))
  have ht : 0 < b-2*a := by
    by_contra! ht
    linarith only [h.gap,mul_nonpos_of_nonneg_of_nonpos hb.le ht,
      mul_le_mul_of_nonneg_left he.le ha.le,sq_pos_of_pos ha]
  have hh : (Real.sqrt 3*a)^2 < (b-2*a)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [h.gap]
  unfold slope
  linarith only [lt_of_pow_lt_pow_left₀ 2 ht.le hh]

theorem slopes : (1-majority)*slope^2 = majority := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold majority slope
  linarith only [he,congrArg (fun x => Real.sqrt 3*x) he]

theorem majority_lt : majority < 1 := by
  have he : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold majority;linarith only [he]

theorem majority_lower : (933:ℝ)/1000 < majority := by
  have he : 1.732 < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold majority;linarith only [he]

theorem slope_lower : (3732:ℝ)/1000 < slope := by
  unfold slope;have he := majority_lower;unfold majority at he;linarith only [he]

theorem tilted (ha : 0 < a) (hb : 0 < b) (hr : slope*a < b)
    (hp : blend p (a^2) (b^2) = 0) : majority < p := by
  have hs := pow_lt_pow_left₀ hr (show 0 ≤ slope*a by unfold slope;positivity)
    (show (2:ℕ) ≠ 0 by decide)
  have hh := mul_lt_mul_of_pos_left hs (sub_pos.mpr majority_lt)
  rw [mul_pow,←mul_assoc,slopes] at hh
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ a^2+b^2 by positivity)
  unfold blend at hp
  linarith only [hp,hh]

theorem interior (ha : 0 < a) (hb : 0 < b) (hp : blend p (a^2) (b^2) = 0) :
    0 < p ∧ 0 < 1-p := by
  unfold blend at hp
  have he : p*(a^2+b^2) = b^2 := by linarith only [hp]
  have hf : (1-p)*(a^2+b^2) = a^2 := by linarith only [hp]
  exact ⟨pos_of_mul_pos_left (he.symm ▸ sq_pos_of_pos hb) (by positivity),
    pos_of_mul_pos_left (hf.symm ▸ sq_pos_of_pos ha) (by positivity)⟩

end Impact.Phase

