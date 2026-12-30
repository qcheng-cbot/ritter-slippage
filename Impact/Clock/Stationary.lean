import Impact.Clock.Transport
/-! Optimality under reallocation of time between the two intervals. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

variable {m : ℝ → Mix} {M c : ℝ}

def load (m : ℝ → Mix) (t : ℝ) :=
  Z m t * future (X m) t / 2 - threshold*square m t

def changeI (m : ℝ → Mix) (c : ℝ) (p : ℝ × ℝ) :=
  ((front c p.2 - c)*(1/2)+(portion c p-c)*(-1/4))*raw m p

def changeA (m : ℝ → Mix) (c t : ℝ) := ((front c t-c)*(-1)+0*0)*square m t

theorem stationary (hm : Schedule M m) (hz : I m + threshold*(A m+B m) = 0)
    (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ p, changeI m c p ∂rect unit unit) + threshold*(∫ t, changeA m c t ∂μ) = 0 := by
  have hi : HasDerivAt (fun e => ∫ p, memory m c e p ∂rect unit unit)
      (∫ p, changeI m c p ∂rect unit unit) 0 :=
    integrated _ _ (hm.x.ig_form hm.z _ _)
      (((front_meas c).comp measurable_snd).sub measurable_const)
      ((portion_meas c).sub measurable_const)
      (fun _ => centered (front_mem _ _) hc) (fun _ => centered (portion_mem _ _) hc)
  have ha : HasDerivAt (fun e => ∫ t, outlay m c e t ∂μ)
      (∫ t, changeA m c t ∂μ) 0 :=
    integrated _ _ hm.a.ig ((front_meas c).sub measurable_const) measurable_const
      (fun _ => centered (front_mem _ _) hc) (by intro;norm_num)
  have h : IsLocalMin (total m c) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/2)] with e he
    change total m c 0 ≤ total m c e
    have h0 : |e| < 1/2 := by simpa [Metric.mem_ball,Real.dist_eq] using he
    rw [origin,hz,identity hm hc h0]
    exact (legal hm hc h0).safe
  exact h.hasDerivAt_eq_zero (hi.add ((ha.add_const (B m)).const_mul threshold))

def qweight (m : ℝ → Mix) (w : ℝ → ℝ) (p : ℝ × ℝ) := w p.2*raw m p

theorem dual (hm : Schedule M m) {w : ℝ → ℝ} (hw : Measurable w) (hb : ∀ t, |w t| ≤ 1) :
    Integrable (qweight m w) (rect unit unit) ∧
    Integrable (fun t => w t*(Z m t*future (X m) t)) μ ∧
    (∫ p, qweight m w p ∂rect unit unit) = ∫ t, w t*(Z m t*future (X m) t) ∂μ := by
  have h : Integrable (qweight m w) (rect unit unit) :=
    (hm.x.ig_form hm.z _ _).bdd_mul (hw.comp measurable_snd).aestronglyMeasurable
      ⟨1,fun p => (Real.norm_eq_abs _).trans_le (hb p.2)⟩
  have he : (fun t => ∫ u, qweight m w (u,t) ∂μ) = fun t => w t*(Z m t*future (X m) t) := by
    ext t
    rw [future,Cell.mass,←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    simp only [qweight,raw,integrand,kern]
    ring
  exact ⟨h,he ▸ (show Integrable (fun t => ∫ u, qweight m w (u,t) ∂μ) μ from
    h.integral_prod_right),by rw [integral_prod_symm _ h]; exact congrArg (fun f => ∫ t, f t ∂μ) he⟩

theorem load_ig (hm : Schedule M m) :
    Integrable (load m) μ := by
  obtain ⟨_,ha,_⟩ := dual hm (w:=fun _ => 1) measurable_const (by intro;norm_num)
  simp only [one_mul] at ha
  exact (ha.div_const 2).sub (hm.a.ig.const_mul _)

theorem load_total (hm : Schedule M m) (hz : I m + threshold * (A m+B m) = 0)
    (hab : A m = B m) :
    (∫ t, load m t ∂μ) = I m := by
  obtain ⟨_,ha,he⟩ := dual hm (w:=fun _ => 1) measurable_const (by intro;norm_num)
  simp only [qweight,one_mul] at ha he
  change I m = _ at he
  unfold load
  rw [integral_sub (ha.div_const 2) (hm.a.ig.const_mul _),integral_div,integral_const_mul,←he]
  change I m / 2 - threshold*A m = I m
  rw [←hab] at hz
  linarith

end Impact.Clock
