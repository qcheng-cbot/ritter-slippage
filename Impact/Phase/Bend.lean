import Impact.Phase.Kernel
/-! Each frozen field has a constant part and a three-quarter order
oscillation at the center. Its potential gains another three quarters
in the centered second difference. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Strict Choice
open Relax hiding cut reflect

variable {d h t A C : ℝ} {v : ℝ → ℝ}

theorem spread_ig (h t : ℝ) : Integrable (fun u => spread h (u-t)) μ := by
  simp only [spread,show ∀ u : ℝ, u-t+h = u-(t-h) by intro u;ring,
    show ∀ u : ℝ, u-t-h = u-(t+h) by intro u;ring]
  exact ((G_intR _ _).sub (G_intR _ _)).abs.add ((G_intR _ _).sub (G_intR _ _)).abs

theorem spread_size (hh : 0 < h) (ht : 0 ≤ t-h) (hu : t+h ≤ 1) :
    unit.mass (fun u => spread h (u-t)) ≤ 6*rad h := by
  have hl := diff_bound ht (show t-h ≤ t by linarith) (by linarith)
  have hr := diff_bound (show 0 ≤ t by linarith) (show t ≤ t+h by linarith) hu
  rw [sub_sub_cancel] at hl
  rw [add_sub_cancel_left] at hr
  simp only [spread,show ∀ u : ℝ, u-t+h = u-(t-h) by intro u;ring,
    show ∀ u : ℝ, u-t-h = u-(t+h) by intro u;ring]
  unfold Cell.mass at *
  erw [integral_add ((G_intR unit (t-h)).sub (G_intR unit t)).abs
    ((G_intR unit t).sub (G_intR unit (t+h))).abs]
  simp only [Pi.sub_apply] at *
  linarith only [hl,hr]

theorem bend_future (hv : Nice v) (t h : ℝ) :
    bend (future v) h t = ∫ u, bend G h (u-t) * v u ∂μ := by
  rw [bend,delta_eq hv,delta_eq hv]
  erw [←integral_sub
    (mult_ig ((G_intR unit (t+h)).sub (G_intR unit t)) hv)
    (mult_ig ((G_intR unit t).sub (G_intR unit (t-h))) hv)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [Pi.sub_apply]
  rw [bend,show u-(t+h)=u-t-h by ring, show u-(t-h)=u-t+h by ring];ring

theorem bend_ig (v : ℝ → ℝ) (hv : Nice v) (h t : ℝ) :
    Integrable (fun u => bend G h (u-t) * v u) μ := by
  apply mult_ig _ hv
  simp only [bend,show ∀ u : ℝ, u-t+h = u-(t-h) by intro u;ring,
    show ∀ u : ℝ, u-t-h = u-(t+h) by intro u;ring]
  exact ((G_intR _ _).sub (G_intR _ _)).sub ((G_intR _ _).sub (G_intR _ _))

theorem bend_near (hv : Nice v) (hh : 0 < h) (ht : 0 ≤ t-h) (hu : t+h ≤ 1)
    (hc : 0 ≤ C) (he : ∀ᵐ u : ℝ, |v u| ≤ C*rad (u-t)) :
    |bend (future v) h t| ≤ 12*C*h^(3/2:ℝ) := by
  rw [bend_future hv]
  apply abs_integral_le_integral_abs.trans
  trans ∫ u, C*(2*rad h)*spread h (u-t) ∂μ
  · apply integral_mono_ae (bend_ig _ hv h t).abs ((spread_ig h t).const_mul _)
    filter_upwards [ae_restrict_of_ae he] with u hv'
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hv' (abs_nonneg _)).trans ?_
    rw [mul_left_comm, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (bend_bound hh _) hc
  rw [integral_const_mul]
  have hp := rad_pos hh
  exact (mul_le_mul_of_nonneg_left (spread_size hh ht hu)
    (show 0 ≤ C*(2*rad h) by positivity)).trans_eq (by rw [←rad_sq hh];ring)

def residueBound (C d : ℝ) := 12*C+C*(2*G d/d)

theorem residue_pos (hc : 0 < C) (hd : 0 < d) : 0 < residueBound C d := by
  have he := G_nn d;unfold residueBound;positivity

theorem bend_future_bound (hv : Nice v) (hh : 0 < h) (h1 : h ≤ 1)
    (hd : 0 < d) (ht : d ≤ t-h) (hu : d ≤ 1-(t+h))
    (hc : 0 < C) (ha : |A| ≤ C) (he : ∀ᵐ u : ℝ, |v u-A| ≤ C*rad (u-t)) :
    |bend (future v) h t| ≤ residueBound C d*h^(3/2:ℝ) := by
  have ht1 : 0 ≤ t-h := hd.le.trans ht
  have hk := bend_near (hv.sub (Nice.const A)) hh ht1 (by linarith) hc.le he
  have hx : bend (future (fun u => v u-A)) h t = bend (future v) h t - bend F h (1-t)*A := by
    simp only [bend,future_sub hv (Nice.const _),future_const A ht1,
      future_const A (show 0 ≤ t by linarith),future_const A (show 0 ≤ t+h by linarith),
      show 1-(t+h)=1-t-h by ring,show 1-(t-h)=1-t+h by ring];ring
  rw [hx] at hk
  have hz := bend_away hh h1 hd (show d ≤ 1-t-h by linarith)
  have hb := mul_le_mul hz ha (abs_nonneg A) ((abs_nonneg _).trans hz)
  rw [←abs_mul] at hb
  unfold residueBound
  rw [abs_le] at hk hb ⊢
  constructor <;> linarith only [hk.1,hk.2,hb.1,hb.2]

theorem bend_past_bound (hv : Nice v) (hh : 0 < h) (h1 : h ≤ 1)
    (hd : 0 < d) (ht : d ≤ t-h) (hu : d ≤ 1-(t+h))
    (hc : 0 < C) (ha : |A| ≤ C) (he : ∀ᵐ u : ℝ, |v u-A| ≤ C*rad (u-t)) :
    |bend (past v) h t| ≤ residueBound C d*h^(3/2:ℝ) := by
  have hr : ∀ᵐ u : ℝ, |flipTime v u-A| ≤ C*rad (u-(1-t)) := by
    filter_upwards [(volume.measurePreserving_sub_left (1:ℝ)).quasiMeasurePreserving.ae he]
      with u hx
    rw [rad_swap,show 1-t-u=1-u-t by ring];exact hx
  have heq : bend (past v) h t = bend (future (flipTime v)) h (1-t) := by
    simp only [bend,Moving.reflect,show 1-(t+h)=1-t-h by ring,show 1-(t-h)=1-t+h by ring];ring
  rw [heq]
  exact bend_future_bound (refl_nice hv) hh h1 hd (by linarith) (by linarith) hc ha hr

end Impact.Phase

