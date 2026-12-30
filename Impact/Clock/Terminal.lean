import Impact.Clock.Law
/-! The endpoint equations for every optimal time share. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

structure Anchor (m : ℝ → Mix) (M L r : ℝ) : Prop where
  legal : Schedule M m
  volume : 0 < B m
  zero : I m + threshold*(A m+B m) = 0
  minimum : Proper m L
  last : Wins (forward m L 1) 0 r
  amount : 2*r^4 = 3*B m
  cap : |r| ≤ M

variable {m : ℝ → Mix} {M c L r z y q y₁ : ℝ}

theorem anchor (hm : Schedule M m) (hb : 0 < B m)
    (hz : I m+threshold*(A m+B m) = 0) (hl : Proper m L) : ∃ r, Anchor m M L r := by
  obtain ⟨r,hr,hv,he⟩ := global_min hm hl (right_mem_Icc.mpr zero_le_one)
  have hd := law hm hz (hm.optimal_scale hb hz.le) hl (right_mem_Icc.mpr zero_le_one)
  rw [back_one] at hv he
  rw [right,←he,value_at hv] at hd
  have hh := hz
  rw [hm.optimal_scale hb hz.le] at hh
  refine ⟨r,hm,hb,hz,hl,hv,?_,hr⟩
  apply mul_left_cancel₀ Ritter.strict_pos.ne' (a:=threshold)
  linarith only [hd,hh]

theorem Anchor.ne (h : Anchor m M L r) : r ≠ 0 := by
  have h0 := h.amount
  rintro rfl
  simp only [zero_pow (by decide : 4 ≠ 0),mul_zero] at h0
  linarith [h.volume]

theorem field_endpoint (h : Wins y₁ 0 r) (hr : r ≠ 0) :
    |y₁| = threshold*(1+2*r^2) ∧
    y₁*r = -threshold*(1+2*r^2)*|r| := by
  have he := h.cubic
  have hp := Ritter.strict_pos
  rcases lt_or_gt_of_ne hr with hn|hn
  · rw [abs_of_neg hn] at he ⊢
    have hy : y₁ = threshold*(1+2*r^2) := by
      apply mul_right_cancel₀ hr
      linarith only [he]
    rw [hy,abs_of_pos (by positivity)]
    constructor <;> ring
  rw [abs_of_pos hn] at he ⊢
  have hy : y₁ = -(threshold*(1+2*r^2)) := by
    apply mul_right_cancel₀ hr
    linarith only [he]
  rw [hy,abs_neg,abs_of_pos (by positivity)]
  constructor <;> ring

theorem Anchor.field (h : Anchor m M L r) :
    |forward m L 1| = threshold*(1+Real.sqrt (6*B m)) := by
  rw [(field_endpoint h.last h.ne).1,←Real.sqrt_sq (by positivity : 0 ≤ 2*r^2),
    show (2*r^2)^2 = 6*B m by linarith [h.amount]]

theorem endpoint_cost (h : Wins y₁ 0 r) (hr : r ≠ 0) (z : ℝ) :
    threshold*(billRate z - billRate r)^2 ≤ H y₁ 0 z - H y₁ 0 r := by
  have he := (field_endpoint h hr).2
  have hp := Ritter.strict_pos
  rw [value_at h,H,billRate,billRate]
  rcases lt_or_gt_of_ne hr with hn|hn
  · rw [abs_of_neg hn] at he ⊢
    have hy : y₁ = threshold*(1+2*r^2) := by
      apply mul_right_cancel₀ hr
      linarith only [he]
    rw [hy]
    rcases le_total z 0 with hz|hz
    · rw [abs_of_nonpos hz];exact le_of_eq (by ring)
    rw [abs_of_nonneg hz];linarith only [mul_nonneg hp.le (sq_nonneg z)]
  rw [abs_of_pos hn] at he ⊢
  have hy : y₁ = -(threshold*(1+2*r^2)) := by
    apply mul_right_cancel₀ hr
    linarith only [he]
  rw [hy]
  rcases le_total z 0 with hz|hz
  · rw [abs_of_nonpos hz];linarith only [mul_nonneg hp.le (sq_nonneg z)]
  rw [abs_of_nonneg hz];exact le_of_eq (by ring)

theorem signed_gap (z r : ℝ) :
    |z-r| * |r| ≤ 2*|billRate z-billRate r| := by
  have h1 := le_abs_self (billRate z-billRate r)
  have h2 := neg_le_abs (billRate z-billRate r)
  rw [←abs_mul,abs_le]
  unfold billRate at *
  rcases le_total z 0 with hz|hz <;> rcases le_total r 0 with hr|hr
  · rw [abs_of_nonpos hz,abs_of_nonpos hr] at h1 h2 ⊢
    rcases le_total z r with h|h <;> constructor <;>
      nlinarith [abs_nonneg (-r- -z),abs_nonneg (z* -z-r* -r)]
  · rw [abs_of_nonpos hz,abs_of_nonneg hr] at h1 h2 ⊢
    constructor <;> nlinarith [sq_nonneg (z+r)]
  · rw [abs_of_nonneg hz,abs_of_nonpos hr] at h1 h2 ⊢
    constructor <;> nlinarith [sq_nonneg (z+r)]
  rw [abs_of_nonneg hz,abs_of_nonneg hr] at h1 h2 ⊢
  rcases le_total z r with h|h <;> constructor <;>
    nlinarith [abs_nonneg (z*z-r*r)]

end Impact.Clock
