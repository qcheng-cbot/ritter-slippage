import Impact.Clock.Terminal
/-! Stability under perturbation of the terminal scalar problem. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice
open Moving
variable {m : ℝ → Mix} {M c L r t z y q y₁ : ℝ}

theorem signed_stability (h : Wins y₁ 0 r) (hr : r ≠ 0) (hz : Wins y q z) :
    threshold*|billRate z-billRate r| ≤ |y-y₁|+2*|q|/|r| := by
  have ha := abs_pos.mpr hr
  have hb : 2*|q|/|r| * |billRate z-billRate r| ≥ |z-r| * |q| := by
    rw [ge_iff_le,div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_right (signed_gap z r) (abs_nonneg q)]
  rcases (abs_nonneg (billRate z-billRate r)).eq_or_lt with eq|hp
  · rw [←eq,mul_zero];positivity
  apply le_of_mul_le_mul_right _ hp
  have hd := endpoint_cost h hr z
  have hs := hz r
  have h1 := neg_le_abs ((y-y₁)*(billRate z-billRate r))
  have h2 := neg_le_abs ((z-r)*q)
  rw [abs_mul] at h1 h2
  rw [mul_assoc,←pow_two,sq_abs]
  unfold H at hs hd
  unfold billRate at *
  rw [div_eq_mul_inv] at hb ⊢
  linarith only [hb,hd,hs,h1,h2]

def width (M r : ℝ) :=
  (3*(1*M+1*M)+2*(3*(1*M^2+1*M^2))/|r|)/threshold
def band (M r : ℝ) := 2*width M r/|r|

theorem Anchor.bound (h : Anchor m M L r) : 0 < width M r ∧ 0 < band M r := by
  have hp := Ritter.strict_pos
  have hm := (abs_pos.mpr h.ne).trans_le h.cap
  have hr := abs_pos.mpr h.ne
  have hw : 0 < width M r := by unfold width;positivity
  exact ⟨hw,by unfold band;positivity⟩

theorem Anchor.close (h : Anchor m M L r) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : Wins (past (Z m) t+L) (future (X m) t) z) :
    |billRate z-billRate r| ≤ width M r*Real.sqrt (1-t) ∧
    |z-r| ≤ band M r*Real.sqrt (1-t) := by
  have hh := signed_stability h.last h.ne hz
  have he := back_one m
  have hy := past_mod h.legal.z ht (right_mem_Icc.mpr zero_le_one)
  have hq := future_mod h.legal.x ht (right_mem_Icc.mpr zero_le_one)
  rw [backward,clip_eq (right_mem_Icc.mpr zero_le_one)] at he
  rw [forward,clip_eq (right_mem_Icc.mpr zero_le_one),add_sub_add_right_eq_sub] at hh
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hy hq
  rw [he,sub_zero] at hq
  have hc : |billRate z-billRate r| ≤ width M r*Real.sqrt (1-t) := by
    rw [width,div_mul_eq_mul_div,le_div_iff₀ Ritter.strict_pos]
    have hs := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2))
      (abs_nonneg r)
    simp only [div_eq_mul_inv] at hh hs ⊢
    linarith only [hh,hy,hs]
  refine ⟨hc,?_⟩
  rw [band,div_mul_eq_mul_div,le_div_iff₀ (abs_pos.mpr h.ne)]
  linarith only [hc,signed_gap z r]

theorem active_fields {w : Mix} {a : ℝ → ℝ} {C : ℝ}
    (h : Minimum y q w) (hc : ∀ z, Wins y q z → |a z-a r| ≤ C) :
    |(w.buy.d*a w.buy.z + w.sell.d*a (-w.sell.z) +
      (1-w.buy.d-w.sell.d)*a 0)-a r| ≤ C := by
  have one {d z : ℝ} (hd : 0 ≤ d) (he : d*(H y q z-price y q w) = 0) :
      -(d*C) ≤ d*(a z-a r) ∧ d*(a z-a r) ≤ d*C := by
    rcases hd.eq_or_lt with heq|hp
    · simp [←heq]
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')
    have hz : Wins y q z := fun u => hx.trans_le (h u)
    have hh := abs_le.mp (hc z hz)
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hh.1 hp.le],
      mul_le_mul_of_nonneg_left hh.2 hp.le⟩
  have hi := one w.buy.dn h.tight.1
  have hj := one w.sell.dn h.tight.2.1
  have hk := one (z:=0) (show 0 ≤ 1-w.buy.d-w.sell.d by linarith [w.space])
    (by simpa [H] using h.tight.2.2)
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,hk.1,hk.2]

theorem Anchor.near (h : Anchor m M L r) : ∀ᵐ t ∂μ,
    |X m t - billRate r| ≤ width M r*Real.sqrt (1-t) ∧
    |Z m t - r| ≤ band M r*Real.sqrt (1-t) := by
  filter_upwards [h.minimum,ae_restrict_mem unit.meas] with t hh ht
  have h1 := active_fields (a:=billRate) hh (fun _ hz => (h.close (unit.sub ht) hz).1)
  have h2 := active_fields (a:=id) (r:=r) hh (fun _ hz => (h.close (unit.sub ht) hz).2)
  constructor
  · have he : X m t = (m t).buy.d*billRate (m t).buy.z +
        (m t).sell.d*billRate (-(m t).sell.z) +
        (1-(m t).buy.d-(m t).sell.d)*billRate 0 := by
      simp only [X,Mix.x,Side.p,billRate,abs_neg,abs_of_nonneg (m t).buy.zn,
        abs_of_nonneg (m t).sell.zn];ring
    rwa [he]
  · have he : Z m t = (m t).buy.d*id (m t).buy.z +
        (m t).sell.d*id (-(m t).sell.z) + (1-(m t).buy.d-(m t).sell.d)*id 0 := by
      simp only [Z,Mix.z,Side.q,id];ring
    rw [he];exact h2

end Impact.Clock
