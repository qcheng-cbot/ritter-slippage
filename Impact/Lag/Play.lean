import Impact.Lag.Verify

noncomputable section
namespace Impact.Lag
open Cert

theorem kernel_budget {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : x^3 ≤ (3*b/4)^4) : F x ≤ b := by
  have hp : (x ^ (3/4:ℝ))^4 = x^3 := by
    rw [← Real.rpow_mul_natCast hx, show (3/4:ℝ)*(↑(4:ℕ):ℝ) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
  have hq : x ^ (3/4:ℝ) ≤ 3*b/4 := by
    by_contra! h'
    exact (h.trans' hp.le).not_gt (pow_lt_pow_left₀ h' (by positivity) (by decide))
  rw [F,posPow_of_nonneg _ hx]
  linarith only [hq]

section
variable {ι : Type} [Fintype ι] (p : Grid ι) (w : ι → Mix)

theorem finite_descent {h s q b r a : ℝ} {n : ℕ} (hn : 0 < n)
    (hp : p.Mesh h) (hw : p.Balanced w) (hj : p.J w + q * p.D w < 0)
    (hr : 0 < r) (hr' : 0 < 1-2*r) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hF : F (2*(h/(n:ℝ))) ≤ b) (hc : b+s+a ≤ (1-2*r)^2 * q) :
    let v := p.playback w r n hn
    Round v ∧ impact v + s * expense v < -(a * p.D w) := by
  obtain ⟨hv,he,hi⟩ := p.playback_spec w hp hw hr n hn
  have hf : (1-2*r)^2 ≤ shape 2 r * shape 1 r := by
    rw [sq]
    exact mul_le_mul (shape_lower 2 hr) (shape_lower 1 hr) hr'.le (shape_nn _ _)
  have hh := mul_lt_mul_of_pos_left hj ((sq_pos_of_pos hr').trans_le hf)
  have hh' := mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right hf hq))
    (p.D_nn w)
  refine ⟨hv,?_⟩
  linarith only [hh, hh', mul_le_mul_of_nonneg_right hF (p.D_nn w),
    (abs_le.mp hi).2, mul_le_mul_of_nonneg_left he hs]

end


variable {b p q : ℕ} {s : Scale} {d : Data} (h : d.test b s p q = true)
include h

theorem length_eq : d.entries.length = s.T := by
  rw [Data.test,Data.process_eq] at h
  obtain ⟨hn,_⟩ := valid h
  exact hn

def trade (n : ℕ) (hn : 0 < n) (r : ℝ) :=
  (grid s d.entries (length_eq h)).playback (profile s d.entries) r n hn

theorem trade_bound {n : ℕ} (hn : 0 < n) {r v a δ : ℝ}
    (hr : 0 < r) (hr' : 0 < 1-2*r) (hv : 0 ≤ v) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (hF : (2*(1/(s.T:ℝ)/(n:ℝ)))^3 ≤ (3*δ/4)^4)
    (hc : δ+v+a ≤ (1-2*r)^2 * ((p:ℝ)/q)) :
    Round (trade h n hn r) ∧
      impact (trade h n hn r) + v * expense (trade h n hn r) < -(a * (2/5)) := by
  have hh := h
  rw [Data.test,Data.process_eq] at hh
  obtain ⟨hL,hb,he,hj⟩ := valid hh
  have hp := finite_descent _ _ hn (mesh s d.entries hL) hb hj hr hr' hv
    (by positivity) (kernel_budget (by positivity) hd hF) hc
  exact ⟨hp.1,hp.2.trans_le (neg_le_neg (mul_le_mul_of_nonneg_left he ha))⟩
end Impact.Lag
