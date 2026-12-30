import Impact.Rate.Long
/-! The affine chord through the two active speeds.
The squared error is bounded by the slack in a linear moment inequality. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def slope (a b : ℝ) := (a+b)/(a^2+b^2)
def offset0 (a k : ℝ) := a-k*a^2
def mult (a k x : ℝ) := a * (1-k*(Real.sqrt x+a))

variable {a b k d x : ℝ}

theorem slope_pos (ha : 0 < a) (hb : 0 < b) : 0 < slope a b := by
  unfold slope;positivity

theorem offset_other (ha : 0 < a) (hb : 0 < b) :
    offset0 a (slope a b) = -offset0 b (slope a b) := by
  unfold offset0 slope
  field_simp
  ring

theorem chord_pos (ha : 0 < a) (hx : 0 ≤ x) (b k : ℝ) :
    (root x-offset0 a k-k*x)^2 = mult a k x ^ 2 * (-Bins.read a b 0 x) := by
  rw [root_pos hx,Bins.read,Bins.phi_zero b (neg_nonpos.mpr hx),Bins.phi_eq]
  have he : Real.sqrt x-offset0 a k-k*x = -mult a k x*(1-1/a*Real.sqrt x) := by
    unfold offset0 mult
    field_simp
    linear_combination (norm:=ring) k * (Real.sq_sqrt hx)
  rw [he]
  unfold Bins.toll
  ring

theorem read_swap (a b x : ℝ) : Bins.read a b 0 x = Bins.read b a 0 (-x) := by
  simp only [Bins.read,Bins.toll,neg_neg]
  ring

theorem chord_neg (ha : 0 < a) (hb : 0 < b) (hx : x ≤ 0) :
    (root x-offset0 a (slope a b)-slope a b*x)^2 =
      mult b (slope a b) (-x) ^ 2 * (-Bins.read a b 0 x) := by
  rw [read_swap,←chord_pos hb (neg_nonneg.mpr hx),offset_other ha hb,root_neg hx,
    root_pos (neg_nonneg.mpr hx)]
  ring

theorem read_nonpos (a b x : ℝ) : Bins.read a b 0 x ≤ 0 := by
  rcases le_total 0 x with hx|hx
  · rw [Bins.read,Bins.phi_zero b (neg_nonpos.mpr hx),Bins.toll]
    linarith only [Bins.phi_le a x]
  rw [Bins.read,Bins.phi_zero _ hx,Bins.toll]
  linarith only [Bins.phi_le b (-x)]

theorem chord_cap (ha : 0 < a) (hb : 0 < b) :
    ∃ W : ℝ, 0 < W ∧ ∀ x : ℝ, |x| ≤ 512 →
      (root x-offset0 a (slope a b)-slope a b*x)^2 ≤ W * (-Bins.read a b 0 x) := by
  let k := slope a b
  let F (t : ℝ) := 1 + mult a k t ^ 2 + mult b k (-t) ^ 2
  have h : Continuous F := by unfold F mult;fun_prop
  obtain ⟨W,hW⟩ := (isCompact_Icc (a:=(-512:ℝ)) (b:=512)).exists_bound_of_continuousOn h.continuousOn
  have hu (t : ℝ) (ht : |t| ≤ 512) : F t ≤ W :=
    (le_abs_self _).trans (hW t (abs_le.mp ht))
  have hp : 0 < F 0 := by unfold F;positivity
  refine ⟨W,hp.trans_le (hu 0 (by norm_num)),fun x hx => ?_⟩
  have hn := neg_nonneg.mpr (read_nonpos a b x)
  have he := hu x hx
  unfold F k at he
  rcases le_total 0 x with hx|hx
  · rw [chord_pos ha hx b]
    exact mul_le_mul_of_nonneg_right (by linarith only [he,sq_nonneg (mult b (slope a b) (-x))]) hn
  rw [chord_neg ha hb hx]
  exact mul_le_mul_of_nonneg_right (by linarith only [he,sq_nonneg (mult a (slope a b) x)]) hn

end Impact.Rate

