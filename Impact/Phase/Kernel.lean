import Impact.Phase.Holder
/-! A weighted second difference of the singular kernel. Multiplication
by the lag replaces G by a primitive. The estimate only uses monotonicity
and is uniform even if a shifted lag is exactly zero. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Strict Choice
open Relax hiding cut reflect

def bend (v : ℝ → ℝ) (h x : ℝ) := v (x+h)-v x - (v x-v (x-h))
def spread (h x : ℝ) := |G (x+h)-G x|+|G x-G (x-h)|

variable {x y h d : ℝ}

theorem bend_raw (x h : ℝ) : |bend G h x| ≤ spread h x := abs_sub _ _

theorem bend_primitive (hh : 0 ≤ h) (hx : 0 < x-h) :
    |bend F h x| ≤ h*(G (x-h)-G (x+h)) := by
  have hy (a b : ℝ) (ha : x-h ≤ a) (hb : b ≤ x+h) (he : b-a = h) :
      h*G (x+h) ≤ F b-F a ∧ F b-F a ≤ h*G (x-h) := by
    constructor
    · rw [←G_int]
      have ht := intervalIntegral.integral_mono_on (show a ≤ b by linarith)
        (intervalIntegrable_const (c:=G (x+h))) (G_ii a b) (fun t ht =>
          G_anti (hx.trans_le (ha.trans ht.1)) (ht.2.trans hb))
      rwa [intervalIntegral.integral_const,smul_eq_mul,he] at ht
    simpa only [he] using F_far hx ha (show a ≤ b by linarith)
  have hl := hy (x-h) x le_rfl (by linarith) (by ring)
  have hr := hy x (x+h) (by linarith) le_rfl (by ring)
  rw [bend,abs_le]
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]

theorem bend_x (hh : 0 ≤ h) (hx : 0 < x-h) :
    |bend G h x| * x ≤ 2*h*spread h x := by
  have hx' : 0 < x := by linarith
  have hf (a : ℝ) (ha : 0 < a) : F a = 4/3*(G a*a) := by
    rw [F,posPow_of_nonneg _ ha.le,product_G ha]
  have hF := bend_primitive hh hx
  rw [bend,hf _ (by positivity),hf _ hx',hf _ hx,abs_le] at hF
  have hl := G_anti hx (show x-h ≤ x by linarith)
  have hu := G_anti hx' (show x ≤ x+h by linarith)
  rw [spread,abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (sub_nonpos.mpr hl),
    ←abs_of_pos hx',←abs_mul,abs_of_pos hx',bend,abs_le]
  constructor <;> linarith only [hF.1,hF.2,mul_le_mul_of_nonneg_left hl hh,
    mul_le_mul_of_nonneg_left hu hh]

theorem bend_bound (hh : 0 < h) (x : ℝ) :
    |bend G h x| * rad x ≤ 2*rad h*spread h x := by
  have hs : 0 ≤ spread h x := by unfold spread;positivity
  rcases le_or_gt x h with hx|hx
  · by_cases he : x+h ≤ 0
    · rw [bend,G_zero he,G_zero (show x ≤ 0 by linarith),G_zero (show x-h ≤ 0 by linarith)]
      simp only [sub_zero,abs_zero,zero_mul];exact mul_nonneg (by linarith [rad_nn h]) hs
    have ht : |x| ≤ |h| := by rw [abs_of_pos hh,abs_le];exact ⟨by linarith,hx⟩
    rw [mul_comm _ (spread _ _)]
    exact mul_le_mul (bend_raw _ _) ((rad_mono ht).trans (by linarith [rad_nn h])) (rad_nn _) hs
  have hx' := hh.trans hx
  have hp (y : ℝ) (hy : 0 < y) : rad y = G y*y := by rw [product_G hy,rad_eq hy.le]
  rw [hp x hx',hp h hh]
  have hl := mul_le_mul (bend_x hh.le (sub_pos.mpr hx)) (G_anti hh hx.le)
    (G_nn _) (mul_nonneg (by positivity) hs)
  linarith only [hl]

theorem bend_away (hh : 0 < h) (h1 : h ≤ 1) (hd : 0 < d) (hd' : d ≤ x-h) :
    |bend F h x| ≤ 2*G d/d*h^(3/2:ℝ) := by
  have hx := hd.trans_le hd'
  have hx' : 0 < x+h := by linarith
  have hp : G (x-h)*(x-h) ≤ G (x+h)*(x+h) := by
    rw [product_G hx,product_G hx']
    exact Real.rpow_le_rpow hx.le (by linarith) (by norm_num)
  have he : (G (x-h)-G (x+h))*d ≤ 2*h*G d := by
    have hb := G_anti hx (show x-h ≤ x+h by linarith)
    have hk := G_anti hd (show d ≤ x+h by linarith)
    linarith only [hp,mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left hk hh.le]
  have ha := mul_le_mul_of_nonneg_left he hh.le
  have hb : h^2 ≤ h^(3/2:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hh h1 (by norm_num)
  apply (bend_primitive hh.le hx).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [ha,mul_le_mul_of_nonneg_left hb (G_nn d)]

end Impact.Phase

