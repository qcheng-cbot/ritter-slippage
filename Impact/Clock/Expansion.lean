import Impact.Clock.Side
/-! The first nonconstant term in the terminal signed rate has
fractional order 3/4 and a coefficient fixed by the threshold. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice
open Moving
variable {m : ℝ → Mix} {M t L r y q z y₁ : ℝ}

theorem level_change (h : Wins y₁ 0 r) (hz : Wins y q z) (hs : 0 < r*z) :
    2 * |z| * (y-y₁) + 4*threshold* |z| * (billRate z-billRate r) + q = 0 := by
  have hd := h.cubic
  have ht := hz.cubic
  rw [billRate,billRate]
  rcases (mul_pos_iff.mp hs) with ⟨hr,hv⟩|⟨hr,hv⟩
  · rw [abs_of_pos hr] at hd ⊢
    rw [abs_of_pos hv] at ht ⊢
    have he : y₁ + threshold*(2*r^2+1) = 0 := by
      apply mul_left_cancel₀ hr.ne' (a:=r)
      linarith only [hd]
    linarith only [ht,congrArg (fun v => z*v) he]
  rw [abs_of_neg hr] at hd ⊢
  rw [abs_of_neg hv] at ht ⊢
  have he : y₁ - threshold*(2*r^2+1) = 0 := by
    apply mul_left_cancel₀ hr.ne (a:=r)
    linarith only [hd]
  linarith only [ht,congrArg (fun v => z*v) he]

def chargeBound (M r : ℝ) :=
  4* |r| * margin M r + 2*width M r + 2* |r| * band M r
def residue (M r : ℝ) := chargeBound M r / (2*threshold* |r|)

theorem Anchor.pos (h : Anchor m M L r) : 0 < residue M r ∧ 0 < chargeBound M r := by
  have hp := abs_pos.mpr h.ne
  have hw := h.bound
  have hg := G_nn (1/2)
  have hm : 0 < margin M r := by
    unfold margin allowance
    have hb := hw.2
    positivity
  have hc : 0 < chargeBound M r := by
    unfold chargeBound
    have h1 := hw.1
    have h2 := hw.2
    positivity
  have ht := Ritter.strict_pos
  exact ⟨div_pos hc (by positivity),hc⟩

theorem Anchor.last_error (h : Anchor m M L r) (ht : EndZone M r t)
    (hz : Wins (past (Z m) t+L) (future (X m) t) z) :
    |r*(|z| - |r|)*F (1-t)| ≤ 2* |r| * band M r*(1-t) := by
  have hd := sub_nonneg.mpr ht.2.1
  have h1 : |(|z| - |r|)| ≤ band M r * Real.sqrt (1-t) :=
    (abs_abs_sub_abs_le _ _).trans (h.close ht.mem hz).2
  have h2 : F (1-t) ≤ 2 * Real.sqrt (1-t) := by
    linarith [simple_bound hd (sub_le_self _ ht.mem.1),Real.sqrt_nonneg (1-t)]
  rw [abs_mul,abs_mul,abs_of_nonneg (F_nn _)]
  have hb := h.bound.2
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    h2 (F_nn _) (by positivity)).trans
  exact le_of_eq (by
    rw [show |r| * (band M r * Real.sqrt (1-t)) * (2 * Real.sqrt (1-t)) =
      2* |r| * band M r*(Real.sqrt (1-t))^2 by ring,Real.sq_sqrt hd])

theorem Anchor.rate (h : Anchor m M L r) (ht : EndZone M r t)
    (hz : Wins (past (Z m) t+L) (future (X m) t) z) :
    |billRate z - billRate r + r/(3*threshold)*(1-t)^(3/4:ℝ)| ≤ residue M r*(1-t) := by
  obtain ⟨hp,ha,hb⟩ := h.signed ht hz
  have h0 := level_change h.last hz hp
  have h1 := h.lipschitz ht.1 ht.2.1
  have h2 := h.end_order ht.mem
  have h3 := h.last_error ht hz
  have he : |2 * |z| * ((past (Z m) t+L)-forward m L 1)| ≤
      4* |r| * margin M r*(1-t) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2* |z|)]
    have hl : 2* |z| ≤ 2*(2* |r|) := by linarith
    linarith only [mul_le_mul hl h1 (abs_nonneg _) (by positivity)]
  have hx : |4*threshold* |z| * (billRate z - billRate r) + r* |z| * F (1-t)| ≤
      chargeBound M r*(1-t) := by
    rw [abs_le] at h2 h3 he ⊢
    unfold chargeBound
    unfold billRate at h2 h0 ⊢
    constructor <;> linarith only [h2.1,h2.2,h3.1,h3.2,he.1,he.2,h0]
  have hs := Ritter.strict_pos
  have hi : 0 < |r| := abs_pos.mpr h.ne
  have ht' := sub_nonneg.mpr ht.2.1
  simp only [residue,div_mul_eq_mul_div]
  rw [le_div_iff₀ (by positivity)]
  have hh : 2*threshold* |r| ≤ 4*threshold* |z| := by
    linarith only [mul_lt_mul_of_pos_left ha hs]
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
  rw [←abs_of_nonneg (by positivity : 0 ≤ 4*threshold* |z|),←abs_mul]
  apply le_trans _ hx
  apply le_of_eq
  congr 1
  rw [F,posPow_of_nonneg _ ht']
  field_simp

end Impact.Clock
