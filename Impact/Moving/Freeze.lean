import Impact.Moving.Drift
/-! Subtract the secant through the two active values. The remaining
function has a square-root increment bound even across a jump. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax


def Same (b v : ℝ → ℝ) (K t : ℝ) : Prop :=
  ∀ᵐ u : ℝ, b u = b t → |v u-v t| ≤ K*Real.sqrt |u-t|

def freeze (b v : ℝ → ℝ) (c r t A u : ℝ) :=
  cut c r t*v u - A * localize b c r u

def charge (M K r : ℝ) := 3*M + K + 2*M*(1+lip r)

variable {b v : ℝ → ℝ} {c r t w e u A M K : ℝ}

theorem sqrt_triangle (u e t : ℝ) :
    Real.sqrt |u-t| ≤ Real.sqrt |u-e| + Real.sqrt |t-e| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [abs_sub_comm t e]
  nlinarith only [abs_sub_le u e t, Real.sq_sqrt (abs_nonneg (u-e)),
    Real.sq_sqrt (abs_nonneg (e-t)),
    mul_nonneg (Real.sqrt_nonneg |u-e|) (Real.sqrt_nonneg |e-t|)]

theorem cut_sqrt (hr : 0 < r) (c t u : ℝ) :
    |cut c r u - cut c r t| ≤ (1+lip r)*Real.sqrt |u-t| := by
  have hl := (lip_pos hr).le
  have hp := Real.sqrt_nonneg |u-t|
  rcases le_total |u-t| 1 with hx|hx
  · have hu : |u-t| ≤ Real.sqrt |u-t| := by
      nlinarith [Real.sq_sqrt (abs_nonneg (u-t)), abs_nonneg (u-t)]
    linarith only [cut_lip hr c t u,hp,mul_le_mul_of_nonneg_left hu hl]
  have hu : 1 ≤ Real.sqrt |u-t| := by simpa using Real.sqrt_le_sqrt hx
  rw [_root_.abs_le];constructor <;>
    linarith only [hu,cut_nn c r t,cut_nn c r u,cut_le c r t,cut_le c r u,mul_nonneg hl hp]

theorem Flag.two (hb : Flag b) (hne : b w ≠ b t) (u : ℝ) :
    b u = b t ∨ b u = b w := by
  rcases hb.bit w with hw|hw <;> rcases hb.bit t with ht|ht <;>
    rw [hw,ht] at hne ⊢
  · contradiction
  · exact (hb.bit u).symm
  · exact hb.bit u
  · contradiction

theorem Flag.branch (hb : Flag b) (hne : b w ≠ b t)
    (hA : v w-v t = A*(b w-b t)) (ht : Same b v K t) (hw : Same b v K w)
    (hk : 0 ≤ K) (h : t ≤ w) (he : e = t ∨ e = w) :
    ∀ᵐ u : ℝ, |v u-v t - A*(b u-b t)| ≤ K*(Real.sqrt |u-e| + Real.sqrt (w-t)) := by
  have heq {x : ℝ} (hx : x = t ∨ x = w) : |x-e| ≤ w-t := by
    rcases hx with rfl|rfl <;> rcases he with rfl|rfl <;>
      rw [_root_.abs_le] <;> constructor <;> linarith
  have hu (u x : ℝ) (hx : x = t ∨ x = w) :
      K*Real.sqrt |u-x| ≤ K*(Real.sqrt |u-e|+Real.sqrt (w-t)) :=
    mul_le_mul_of_nonneg_left ((sqrt_triangle u e x).trans
      (add_le_add le_rfl (Real.sqrt_le_sqrt (heq hx)))) hk
  filter_upwards [ht,hw] with u ht' hw'
  rcases hb.two hne u with hx|hx
  · rw [hx,sub_self,mul_zero,sub_zero]
    exact (ht' hx).trans (hu u t (Or.inl rfl))
  rw [hx,←hA,sub_sub_sub_cancel_right]
  exact (hw' hx).trans (hu u w (Or.inr rfl))

theorem Flag.frozen (hb : Flag b) (hr : 0 < r) (hM : 0 < M)
    (hv : |v t| ≤ M) (hne : b w ≠ b t) (ha : |A| ≤ 2*M)
    (hA : v w-v t = A*(b w-b t)) (ht : Same b v K t) (hw : Same b v K w)
    (hk : 0 ≤ K) (h : t ≤ w) (he : e = t ∨ e = w) (c : ℝ) :
    Drift (freeze b v c r t A) e (w-t) (charge M K r) := by
  have hl := lip_pos hr
  have hp (y : ℝ) : |cut c r t*y| ≤ |y| := by
    rw [abs_mul,abs_of_nonneg (cut_nn _ _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _ _)
  refine ⟨cut c r t*(v t-A*b t), (hp _).trans ?_, ?_⟩
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    have hu := (mul_le_of_le_one_right (abs_nonneg A) (hb.abs_le t)).trans ha
    unfold charge
    linarith only [hv,hu,hk,hM,mul_pos hM hl]
  filter_upwards [hb.branch hne hA ht hw hk h he] with u hu
  let J := Real.sqrt |u-e| + Real.sqrt (w-t)
  have hj : 0 ≤ J := by unfold J;positivity
  have hg : |cut c r u-cut c r t| ≤ (1+lip r)*J := by
    apply (cut_sqrt hr c t u).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases he with rfl|rfl
    · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    · simpa only [abs_sub_comm t e,abs_of_nonneg (sub_nonneg.mpr h)] using sqrt_triangle u e t
  have hd : |A*b u*(cut c r u-cut c r t)| ≤ 2*M*((1+lip r)*J) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg A) (hb.abs_le u)).trans ha)
      hg (abs_nonneg _) (by positivity)
  rw [show freeze b v c r t A u - cut c r t*(v t-A*b t) =
    cut c r t*(v u - v t - A*(b u-b t)) - A*b u*(cut c r u-cut c r t) by
    unfold freeze localize;ring]
  apply (abs_sub _ _).trans
  refine (add_le_add ((hp _).trans hu) hd).trans ?_
  change K*J+_ ≤ charge M K r*J
  unfold charge
  linarith only [mul_nonneg hM.le hj]

end Impact.Moving
