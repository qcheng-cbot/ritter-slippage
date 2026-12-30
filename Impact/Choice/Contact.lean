import Impact.Choice.Hamilton
/-! Active actions attain the scalar minimum. Away from zeros of the
backward field the zero action is strictly suboptimal. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

def Wins (y q r : ℝ) := ∀ u, H y q r ≤ H y q u

def billRate (r : ℝ) := r * |r|

theorem rate_deriv (x : ℝ) : HasDerivAt billRate (2*|x|) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · have hh : billRate =ᶠ[𝓝 x] fun t => -(t^2) := by
      filter_upwards [gt_mem_nhds h] with t ht
      rw [billRate,abs_of_neg ht];ring
    rw [abs_of_neg h]
    apply HasDerivAt.congr_of_eventuallyEq _ hh
    convert (hasDerivAt_pow 2 x).neg using 1
    simp
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add,abs_zero,mul_zero]
    apply Tendsto.congr' _ (show Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) from by
      simpa using ((continuous_abs : Continuous (fun t : ℝ => |t|)).continuousWithinAt
        (x:=(0:ℝ)) (s:={0}ᶜ) : ContinuousWithinAt _ _ _).tendsto)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    simp [billRate,hn]
  · have hh : billRate =ᶠ[𝓝 x] fun t => t^2 := by
      filter_upwards [lt_mem_nhds h] with t ht
      rw [billRate,abs_of_pos ht];ring
    rw [abs_of_pos h]
    apply HasDerivAt.congr_of_eventuallyEq _ hh
    simpa using hasDerivAt_pow 2 x

variable {y q r : ℝ} {w : Mix}

theorem Wins.cubic (h : Wins y q r) :
    2 * |r| * y + q + threshold * (4*r^3+2*r) = 0 := by
  have hm : IsLocalMin (H y q) r := Eventually.of_forall h
  apply hm.hasDerivAt_eq_zero
  have h1 := ((rate_deriv r).mul_const y).add ((hasDerivAt_id' r).mul_const q)
  have h2 := ((hasDerivAt_pow 4 r).add (hasDerivAt_pow 2 r)).const_mul threshold
  simpa only [Nat.cast_ofNat,one_mul,show 4-1= (3:ℕ) from rfl,
    show 2-1=(1:ℕ) from rfl,pow_one] using h1.add h2

theorem price_mix (y q : ℝ) (w : Mix) :
    price y q w = w.buy.d * H y q w.buy.z + w.sell.d * H y q (-w.sell.z) := by
  simp only [price,H,Mix.cost,Mix.x,Mix.z,Mix.a,Mix.b,Side.p,Side.q,Side.e,
    abs_neg,abs_of_nonneg w.buy.zn,abs_of_nonneg w.sell.zn]
  ring

theorem Minimum.le_zero (h : Minimum y q w) : price y q w ≤ 0 := by
  simpa [H] using h 0

theorem Minimum.tight (h : Minimum y q w) :
    w.buy.d*(H y q w.buy.z-price y q w) = 0 ∧
    w.sell.d*(H y q (-w.sell.z)-price y q w) = 0 ∧
    (1-w.buy.d-w.sell.d)*(-price y q w) = 0 := by
  have ha := mul_nonneg w.buy.dn (sub_nonneg.mpr (h w.buy.z))
  have hb := mul_nonneg w.sell.dn (sub_nonneg.mpr (h (-w.sell.z)))
  have hc := mul_nonneg (show 0 ≤ 1-w.buy.d-w.sell.d by linarith [w.space])
    (neg_nonneg.mpr h.le_zero)
  have he := price_mix y q w
  exact ⟨by linarith only [ha,hb,hc,he],by linarith only [ha,hb,hc,he],
    by linarith only [ha,hb,hc,he]⟩

theorem Minimum.buy (h : Minimum y q w) (hb : 0 < w.buy.d) : Wins y q w.buy.z := by
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h.tight.1).resolve_left hb.ne')
  intro u;rw [he];exact h u

theorem Minimum.sell (h : Minimum y q w) (hs : 0 < w.sell.d) : Wins y q (-w.sell.z) := by
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h.tight.2.1).resolve_left hs.ne')
  intro u;rw [he];exact h u

theorem Wins.ne (h : Wins y q r) (hq : q ≠ 0) : r ≠ 0 := by
  intro hr;subst r;exact hq (by simpa using h.cubic)

theorem Minimum.full (h : Minimum y q w) (hq : q ≠ 0) :
    w.buy.d + w.sell.d = 1 := by
  have h0 : price y q w ≠ 0 := by
    intro he
    have hw : Wins y q 0 := by intro u; simpa [H,he] using h u
    exact hw.ne hq rfl
  have he := (mul_eq_zero.mp h.tight.2.2).resolve_right (neg_ne_zero.mpr h0)
  linarith only [he]

def Pure (w : Mix) := ¬(0 < w.buy.p ∧ 0 < w.sell.p)

theorem Minimum.deterministic (h : Minimum y q w) (hq : q ≠ 0) (hp : Pure w) :
    Wins y q w.z ∧ w.x = billRate w.z := by
  have H1 := h.full hq
  rcases w.buy.dn.eq_or_lt with hb|hb
  · have hs : w.sell.d = 1 := by linarith only [hb,H1]
    have ha := h.sell (by linarith)
    simp only [Mix.z,Mix.x,Side.q,Side.p,←hb,zero_mul,hs,one_mul,zero_sub]
    exact ⟨ha,by rw [billRate,abs_neg,abs_of_nonneg w.sell.zn];ring⟩
  · have ha := h.buy hb
    have hs : w.sell.d = 0 := by
      refine le_antisymm (le_of_not_gt fun ht => ?_) w.sell.dn
      exact hp ⟨mul_pos hb (sq_pos_of_ne_zero (ha.ne hq)),
        mul_pos ht (sq_pos_of_ne_zero (neg_ne_zero.mp ((h.sell ht).ne hq)))⟩
    have hb1 : w.buy.d = 1 := by linarith only [hs,H1]
    simp only [Mix.z,Mix.x,Side.q,Side.p,hb1,one_mul,hs,zero_mul,sub_zero]
    exact ⟨ha,by rw [billRate,abs_of_nonneg w.buy.zn];ring⟩

end Impact.Choice
