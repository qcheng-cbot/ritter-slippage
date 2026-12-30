import Impact.Whole.Volume
import Impact.Phase.Results
/-! A price tie on an optimizer satisfies a stronger condition
than a price tie with freely prescribed coefficients. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Choice Strict Relax Phase

variable {m : ℝ → Mix} {M y q t a b p : ℝ}

theorem cost_floor : (0.0245:ℝ) < threshold := by
  linarith only [Witness.lower]

theorem optimal_volume (hm : Schedule M m) (hb : 0 < B m)
    (hz : I m+threshold*(A m+B m)=0) : B m < 3/4 := by
  have hs := hm.optimal_scale hb hz.le
  have hi : I m + 0.049*B m < 0 := by
    rw [hs] at hz
    linarith only [hz,mul_lt_mul_of_pos_right cost_floor hb]
  linarith only [hi,(cap hm hs hi.le).2]

theorem optimal_q (hm : Schedule M m) (hb : 0 < B m) (hz : I m+threshold*(A m+B m)=0)
    (ht : t ∈ unit.dom) : future (X m) t ^ 2 < 0.613 := by
  have hs := hm.optimal_scale hb hz.le
  have hr : Real.sqrt (2/3) ≤ 0.817 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hh := projected_X hm t
  rw [Qeq m ht,hs] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hr hb.le,optimal_volume hm hb hz]

theorem cutoff (h : Tie y q a b) (he : q^2 < 0.613) : a^2+b^2 < 8 := by
  by_contra! hf
  let U := a^2+b^2
  have hu : 8 ≤ U := hf
  have hl : U < 2*(a-b)^2 := by unfold U;linarith only [h.gap]
  have ht : 0.0245^2 < threshold^2 :=
    pow_lt_pow_left₀ cost_floor (by norm_num) (by decide)
  have hq : 2*threshold^2 * U^3 < q^2 := by
    have hs := Ritter.strict_pos
    have hi : 0 < U := by linarith only [hu]
    have hr := mul_lt_mul_of_pos_left hl (show 0 < 2*threshold^2*U^2 by positivity)
    rw [h.price]
    change 2*threshold^2 * U^3 < (2*threshold*(a-b)*U)^2
    linarith only [hr]
  have hw : (8:ℝ)^3 ≤ U^3 := pow_le_pow_left₀ (by norm_num) hu 3
  linarith only [hq,he,ht,mul_le_mul_of_nonneg_left hw (sq_nonneg threshold)]

theorem sixteen (h : Tie y q a b) (he : q^2 < 0.613) (hr : a < b) :
    16*a^2 < b^2 := by
  have hi := mul_lt_mul_of_pos_left (cutoff h he) (sub_pos.mpr h.gap)
  have hg : 0 < (4*b-a)*(b-4*a) := by linarith only [hi,h.relation]
  have hs : 0 < 4*b-a := by linarith only [hr,h.bpos]
  have hb : 0 < b-4*a := pos_of_mul_pos_right hg hs.le
  linarith only [mul_pos hb (show 0 < b+4*a by linarith only [h.bpos,h.apos])]

theorem dichotomy (h : Tie y q a b) (he : q^2 < 0.613) :
    16*a^2 < b^2 ∨ 16*b^2 < a^2 := by
  rcases lt_trichotomy a b with h'|h'|h'
  · exact Or.inl (sixteen h he h')
  · exact False.elim (by subst b;linarith only [h.gap,sq_nonneg a])
  exact Or.inr (sixteen h.symm (by rwa [neg_sq]) h')

theorem share (h : 16*a^2 < b^2)
    (hz : p*a^2=(1-p)*b^2) : 16/17 < p := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ a^2+b^2 by positivity)
  linarith only [hz,h]

theorem every_pair (hm : Schedule M m) (hb : 0 < B m) (hz : I m+threshold*(A m+B m)=0) :
    ∀ᵐ t ∂μ, 0 < (m t).buy.d → 0 < (m t).sell.d →
      0 < (m t).buy.z → 0 < (m t).sell.z →
        (m t).buy.z^2+(m t).sell.z^2 < 8 ∧
          (16*(m t).buy.z^2 < (m t).sell.z^2 ∨ 16*(m t).sell.z^2 < (m t).buy.z^2) := by
  obtain ⟨L,hL⟩ := support hm hz
  filter_upwards [hL,ae_restrict_mem unit.meas] with t h ht
  intro hu hw ha hb'
  have hi : Tie (past (Z m) t+L) (future (X m) t) (m t).buy.z (m t).sell.z :=
    ⟨ha,hb',h.buy hu,h.sell hw⟩
  have he := optimal_q hm hb hz ht
  exact ⟨cutoff hi he,dichotomy hi he⟩

end Impact.Whole

