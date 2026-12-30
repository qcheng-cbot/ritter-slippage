import Impact.Bins.Detector
/-! The lower tests have weak limits given by the relaxed first and
second moments. The clipping error tends to zero on every cell. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Bins
open Relax Strict FiniteRate

variable {u x : ℕ → ℝ → ℝ} {m : ℝ → Mix} {E : ℝ → ℝ}

def read (a b e y : ℝ) :=
  phi a y+(1-toll e)*phi b (-y)-(1-toll e)

def test (a b e : ℝ) (s t : Side) :=
  spent (1/a) s.q s.p + (1-toll e)*spent (1/b) t.q t.p - (1-toll e)

def time (C : Cell) (v : ℝ → ℝ) (A e : ℝ) :=
  C.mass (fun t => mark A e (v t))

theorem End.buy (h : End u x m E) (a b e : ℝ) :
    Trace (fun n t => read a b e (x n t)) (fun t => test a b e (m t).buy (m t).sell) :=
  (((h.cl.buyRoot.scale (2*(1/a))).sub (h.cl.buyVol.scale ((1/a)^2))).add
    (((h.cl.sellRoot.scale (2*(1/b))).sub (h.cl.sellVol.scale ((1/b)^2))).scale
      (1-toll e))).sub (Trace.const (1-toll e))

theorem End.sell (h : End u x m E) (a b e : ℝ) :
    Trace (fun n t => read a b e (-(x n t))) (fun t => test a b e (m t).sell (m t).buy) := by
  simp only [read,neg_neg]
  exact (((h.cl.sellRoot.scale (2*(1/a))).sub (h.cl.sellVol.scale ((1/a)^2))).add
    (((h.cl.buyRoot.scale (2*(1/b))).sub (h.cl.buyVol.scale ((1/b)^2))).scale
      (1-toll e))).sub (Trace.const (1-toll e))

variable {a b e p : ℝ} {C : Cell} {v w F : ℝ → ℝ}

theorem mark_ig (hv : Measurable v) (A e : ℝ) :
    Integrable (fun t => mark A e (v t)) μ := by
  have h : Field 1 (fun t => mark A e (v t)) :=
    ⟨(mark_meas _ _).comp hv,fun t => (abs_of_nonneg (mark_nn _ _ _)).trans_le (mark_le _ _ _)⟩
  exact h.ig

theorem readdown (hv : Measurable v) (hr : ∀ t, Reduced (v t) (w t))
    (hl : Integrable (lost v w) μ)
    (hi : Integrable (fun t => read a b e (w t)) μ)
    (hc : C.dom ⊆ unit.dom) (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (he' : e ≤ 1) :
    C.mass (fun t => read a b e (w t)) -
      ((1/a)^2+(1-toll e)*(1/b)^2) * unit.mass (lost v w) ≤
      toll e * time C v (a^2) e := by
  let k := (1/a)^2+(1-toll e)*(1/b)^2
  have hk : 0 ≤ k := by
    have := sub_nonneg.mpr (toll_cap he he')
    unfold k
    positivity
  have hl' : IntegrableOn (lost v w) unit.dom := hl
  have hL : C.mass (lost v w) ≤ unit.mass (lost v w) :=
    setIntegral_mono_set hl' (ae_of_all _ (fun t => sub_nonneg.mpr (hr t).vol))
      (ae_of_all _ (fun _ h => hc h))
  have hi' : IntegrableOn (fun t => read a b e (w t)) unit.dom := hi
  have hm : IntegrableOn (fun t => mark (a^2) e (v t)) unit.dom := mark_ig hv (a^2) e
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hL hk) _) ?_
  unfold time
  rw [← Cell.mass_mul,← Cell.mass_mul]
  unfold Cell.mass
  have hig := (hl'.mono_set hc).const_mul k
  rw [← integral_sub (hi'.mono_set hc) hig]
  exact integral_mono ((hi'.mono_set hc).sub hig) ((hm.mono_set hc).const_mul _)
    (fun t => lower ha hb he he' (hr t))


theorem detected_time (hv : ∀ n, Measurable (u n))
    (hr : ∀ n t, Reduced (u n t) (x n t))
    (hl : ∀ n, Integrable (lost (u n) (x n)) μ)
    (ho : Tendsto (fun n => unit.mass (lost (u n) (x n))) tailFilter (𝓝 0))
    (ht : Trace (fun n t => read a b e (x n t)) F)
    (hc : C.dom ⊆ unit.dom) (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (he' : e ≤ 1)
    (hf : toll e*(C.len*p) < C.mass F) :
    ∀ᶠ n in tailFilter, C.len*p < time C (u n) (a^2) e := by
  let k := (1/a)^2+(1-toll e)*(1/b)^2
  have hs := (ht.mass hc).sub (ho.const_mul k)
  rw [mul_zero,sub_zero] at hs
  filter_upwards [hs.eventually_const_lt hf] with n hn
  exact lt_of_mul_lt_mul_left
    (hn.trans_le (readdown (hv n) (hr n) (hl n) (ht.terms n) hc ha hb he he')) (toll_pos he).le

theorem End.times (h : End u x m E) {d : ℝ} (hc : C.dom ⊆ unit.dom)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (he' : e ≤ 1)
    (hf : toll e*(C.len*p) < C.mass (fun t => test a b e (m t).buy (m t).sell))
    (hg : toll e*(C.len*d) < C.mass (fun t => test b a e (m t).sell (m t).buy)) :
    ∀ᶠ n in tailFilter, C.len*p < time C (u n) (a^2) e ∧
      C.len*d < time C (-(u n)) (b^2) e := by
  refine (detected_time (fun n => (h.pair n).raw.meas) (fun n => (h.pair n).shrunk)
    (fun n => (h.pair n).ig) h.loss (h.buy _ _ _) hc ha hb he he' hf).and ?_
  have hs (n : ℕ) : lost (-(u n)) (-(x n)) = lost (u n) (x n) := by
    ext
    simp [lost]
  exact detected_time (x:=fun n => -(x n)) (fun n => (h.pair n).raw.meas.neg)
    (fun n t => ((h.pair n).shrunk t).flip) (fun n => by rw [hs];exact (h.pair n).ig)
    (by simp only [hs];exact h.loss) (h.sell _ _ _) hc hb ha he he' hg

end Impact.Bins

