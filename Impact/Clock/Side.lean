import Impact.Clock.Tail
/-! There is an entire final interval on which only one sign can
minimize the local price, and no time can be idle. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

variable {m : ℝ → Mix} {M t L r y q z : ℝ} {w : Mix}

def EndZone (M r t : ℝ) := 1/2 ≤ t ∧ t ≤ 1 ∧ band M r*Real.sqrt (1-t) < |r|/2

theorem EndZone.mem (h : EndZone M r t) : t ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [h.1],h.2.1⟩

theorem Anchor.onset (h : Anchor m M L r) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ t ∈ Icc (1-δ) 1, EndZone M r t := by
  have hc : Continuous (fun x : ℝ => band M r*Real.sqrt (1-x)) := by fun_prop
  obtain ⟨a,ha,he⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=1))
    _ (half_pos (abs_pos.mpr h.ne))
  let δ := min (a/2) (1/2)
  have hp : 0 < δ := by unfold δ;positivity
  have hl : δ ≤ 1/2 := min_le_right _ _
  have hk : δ ≤ a/2 := min_le_left _ _
  refine ⟨δ,hp,hl,fun t ht => ⟨by linarith [ht.1],ht.2,?_⟩⟩
  have hi : dist t 1 < a := by
    rw [Real.dist_eq,abs_lt];constructor <;> linarith [ht.1,ht.2]
  have hh := he hi
  simp only [Real.dist_eq,sub_self,Real.sqrt_zero,mul_zero,sub_zero] at hh
  exact (le_abs_self _).trans_lt hh

theorem near_sign (hr : r ≠ 0) (hc : |z-r| < |r|/2) :
    0 < r*z ∧ |r|/2 < |z| ∧ |z| ≤ 2*|r| := by
  have hp := abs_pos.mpr hr
  refine ⟨?_,by linarith [abs_sub_abs_le_abs_sub r z,abs_sub_comm r z],
    by linarith [abs_sub_abs_le_abs_sub z r]⟩
  rw [abs_lt] at hc
  rcases lt_or_gt_of_ne hr with hn|hn
  · rw [abs_of_neg hn] at hc;exact mul_pos_of_neg_of_neg hn (by linarith [hc.2])
  rw [abs_of_pos hn] at hc
  exact mul_pos hn (by linarith [hc.1])

def Single (w : Mix) :=
  (w.buy.d = 1 ∧ w.sell.d = 0) ∨ (w.buy.d = 0 ∧ w.sell.d = 1)

theorem pure_end (hm : Minimum y q w)
    (h : ∀ z, Wins y q z → 0 < r*z) :
    Single w ∧ w.x = billRate w.z ∧ Wins y q w.z := by
  have hh : price y q w ≠ 0 := by
    intro he
    have hz : Wins y q 0 := fun u => by simpa [he,H] using hm u
    simpa using h 0 hz
  have hd : w.buy.d + w.sell.d = 1 := by
    linarith only [(mul_eq_zero.mp hm.tight.2.2).resolve_right (neg_ne_zero.mpr hh)]
  rcases w.buy.dn.eq_or_lt with hb|hb
  · have hs : w.sell.d = 1 := by linarith
    have ht := hm.sell (by linarith)
    refine ⟨.inr ⟨hb.symm,hs⟩,?_⟩
    simp only [Mix.z,Mix.x,Side.p,Side.q,←hb,hs,zero_mul,one_mul,zero_sub]
    exact ⟨by rw [billRate,abs_neg,abs_of_nonneg w.sell.zn];ring,ht⟩
  have ht := hm.buy hb
  have hs : w.sell.d = 0 := by
    refine le_antisymm (not_lt.mp fun hsd => ?_) w.sell.dn
    have hp := h _ ht
    have hn := h _ (hm.sell hsd)
    rcases le_total 0 r with h0|h0
    · exact hn.not_ge (mul_nonpos_of_nonneg_of_nonpos h0 (neg_nonpos.mpr w.sell.zn))
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg h0 w.buy.zn)
  have hb' : w.buy.d = 1 := by linarith
  refine ⟨.inl ⟨hb',hs⟩,?_⟩
  simp only [Mix.z,Mix.x,Side.p,Side.q,hb',hs,zero_mul,one_mul,sub_zero]
  exact ⟨by rw [billRate,abs_of_nonneg w.buy.zn];ring,ht⟩

theorem Anchor.signed (h : Anchor m M L r) (ht : EndZone M r t)
    (hz : Wins (past (Z m) t+L) (future (X m) t) z) :
    0 < r*z ∧ |r|/2 < |z| ∧ |z| ≤ 2*|r| :=
  near_sign h.ne ((h.close ht.mem hz).2.trans_lt ht.2.2)

theorem Anchor.single (h : Anchor m M L r) (ht : EndZone M r t)
    (hc : Minimum (past (Z m) t+L) (future (X m) t) (m t)) :
    Single (m t) ∧ X m t = billRate (Z m t) ∧
    Wins (past (Z m) t+L) (future (X m) t) (Z m t) :=
  pure_end hc (r:=r) (fun _ hz => (h.signed ht hz).1)

end Impact.Clock
