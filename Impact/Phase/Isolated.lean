import Impact.Phase.Bias
import Impact.Clock.Near
/-! If the backward influence vanishes, the one-time price has a
unique minimizer. Compactness then controls every active level nearby. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {m : ℝ → Mix} {a : ℝ → ℝ} {M c L r z q y C : ℝ} {w : Mix}

theorem alone (hr : Wins y 0 r) (hz : Wins y 0 z) : z = r := by
  by_cases h : r = 0
  · subst r
    have he := le_antisymm (hz 0) (hr z)
    rw [Clock.value_at hz,Clock.value_at hr] at he
    have hf : threshold*z^4 = 0 := by linarith only [he]
    by_contra hn
    exact pow_ne_zero _ hn ((mul_eq_zero.mp hf).resolve_left Ritter.strict_pos.ne')
  have he := Clock.signed_stability hr h hz
  simp only [sub_self,abs_zero,mul_zero,zero_div,add_zero] at he
  have hs := (mul_nonneg Ritter.strict_pos.le (abs_nonneg (billRate z-billRate r))).antisymm' he
  have hi := (mul_eq_zero.mp hs).resolve_left Ritter.strict_pos.ne'
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_mul_le_mul_right _ (abs_pos.mpr h)
  simpa only [hi,mul_zero,zero_mul] using Clock.signed_gap z r

theorem near_winner (hm : Schedule M m) (h : Clock.backward m c = 0)
    (hr : Wins (Clock.forward m L c) 0 r) (ha : Continuous a) (hc : 0 < C) :
    ∀ᶠ t in 𝓝 c, ∀ z ∈ Icc (-M) M, Wins (Clock.forward m L t) (Clock.backward m t) z →
      |a z-a r| ≤ C := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro z _
  by_cases hw : Wins (Clock.forward m L c) 0 z
  · have hi : Continuous (fun p : ℝ × ℝ => |a p.2-a r|) := by fun_prop
    have he : |a z-a r| < C := by rw [alone hr hw,sub_self,abs_zero];exact hc
    have hh := hi.continuousAt (x:=(c,z)) |>.eventually_lt (continuousAt_const (y:=C)) he
    exact hh.mono fun _ ht _ => ht.le
  unfold Wins at hw
  push Not at hw
  obtain ⟨u,hu⟩ := hw
  have hy := (Clock.cf hm L).comp (@continuous_fst ℝ ℝ _ _)
  have hq := (Clock.cb hm).comp (@continuous_fst ℝ ℝ _ _)
  have he : Continuous (fun p : ℝ × ℝ => Clock.localH m L p.1 p.2) := by unfold Clock.localH H;fun_prop
  have hv : Continuous (fun p : ℝ × ℝ => Clock.localH m L p.1 u) := by unfold Clock.localH H;fun_prop
  have hk : Clock.localH m L c u < Clock.localH m L c z := by unfold Clock.localH;rw [h];exact hu
  have hi := (hv.continuousAt (x:=(c,z))).eventually_lt he.continuousAt hk
  exact hi.mono fun _ ht hs => False.elim (ht.not_ge (hs u))

def moment (a : ℝ → ℝ) (w : Mix) :=
  w.buy.d*a w.buy.z + w.sell.d*a (-w.sell.z) + (1-w.buy.d-w.sell.d)*a 0

theorem moment_bound (h : Minimum y q w) (ha : w.buy.z ≤ M) (hb : w.sell.z ≤ M)
    (hc : ∀ z ∈ Icc (-M) M, Wins y q z → |a z-a r| ≤ C) : |moment a w - a r| ≤ C := by
  have one {d z : ℝ} (hd : 0 ≤ d) (hz : z ∈ Icc (-M) M)
      (he : d*(H y q z-price y q w) = 0) :
      -(d*C) ≤ d*(a z-a r) ∧ d*(a z-a r) ≤ d*C := by
    rcases hd.eq_or_lt with heq|hp
    · simp [←heq]
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')
    have hw : Wins y q z := fun u => hx.trans_le (h u)
    have hh := abs_le.mp (hc z hz hw)
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hh.1 hp.le],
      mul_le_mul_of_nonneg_left hh.2 hp.le⟩
  have hp := w.buy.zn.trans ha
  have hi := one w.buy.dn ⟨(neg_nonpos.mpr hp).trans w.buy.zn,ha⟩ h.tight.1
  have hj := one w.sell.dn ⟨neg_le_neg hb,(neg_nonpos.mpr w.sell.zn).trans hp⟩ h.tight.2.1
  have hk := one (z:=0) (show 0 ≤ 1-w.buy.d-w.sell.d by linarith [w.space])
    ⟨neg_nonpos.mpr hp,hp⟩ (by simpa [H] using h.tight.2.2)
  rw [moment,abs_le]
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,hk.1,hk.2]

theorem moment_X (m : ℝ → Mix) (t : ℝ) : moment billRate (m t) = X m t := by
  simp only [moment,X,Mix.x,Side.p,billRate,abs_neg,
    abs_of_nonneg (m t).buy.zn,abs_of_nonneg (m t).sell.zn];ring

theorem moment_Z (m : ℝ → Mix) (t : ℝ) : moment id (m t) = Z m t := by
  simp only [moment,Z,Mix.z,Side.q,id];ring

end Impact.Phase

