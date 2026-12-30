import Impact.Phase.Modulus
/-! Uniform estimates for averages. Centering is convenient because the
Lebesgue point statement uses centered intervals. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {f : ℝ → ℝ} {d D h r x y : ℝ}

def expo : ℝ := 1/16
theorem expo_pos : 0 < expo := by unfold expo;norm_num
theorem expo_le : expo ≤ 1 := by unfold expo;norm_num

theorem Strong.avg (s : Strong f d D) (hr : 0 < r) (hd : r ≤ d)
    (hh : 0 < h) (hu : h ≤ r) (x : ℝ) :
    |Moving.avg (diff f h) r x| ≤ Real.sqrt D*r^expo := by
  have H := s.step h hh (hu.trans hd)
  let I : Cell := ⟨x,x+r,lt_add_of_pos_right x hr⟩
  have hi : I.len = r := by simp [Cell.len,I]
  have he : |box (diff f h) r x|^2 ≤ r * Moving.sq (diff f h) := by
    have hn := cauchy H I
    rw [hi] at hn
    exact (pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2).trans hn
  have hp := s.pos
  have hk := s.bound h hh (hu.trans hd)
  have hb := hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hu (by norm_num)) hp.le)
  have hf : (r^expo)^2 * r = r^(9/8:ℝ) := by
    rw [←Real.rpow_mul_natCast hr.le,←Real.rpow_add_one hr.ne']
    unfold expo;norm_num
  rw [Moving.avg,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  apply le_of_sq_le_sq _ (by positivity)
  refine (he.trans (mul_le_mul_of_nonneg_left hb hr.le)).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hp.le,←hf];ring

theorem Strong.move (s : Strong f d D) (hr : 0 < r) (hd : r ≤ d)
    (hh : 0 < h) (hu : h ≤ r) (x : ℝ) :
    |Moving.avg f r (x+h) - Moving.avg f r x| ≤ Real.sqrt D*r^expo := by
  rw [←s.base.commute hr]
  exact s.avg hr hd hh hu x

theorem Strong.half (s : Strong f d D) (hr : 0 < r) (hd : r ≤ d) (x : ℝ) :
    |middle f r x - middle f (r/2) x| ≤ (2*Real.sqrt D)*r^expo := by
  have hr' := half_pos hr
  have hd' := (half_le_self hr.le).trans hd
  have he := s.avg hr' hd' hr' le_rfl (x-r/2)
  have hi := s.move hr' hd' (show 0 < r/4 by positivity) (by linarith) (x-r/2)
  rw [show x-r/2+r/4=x-r/2/2 by ring] at hi
  have hu := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr'.le (half_le_self hr.le) expo_pos.le)
    (Real.sqrt_nonneg D)
  have hp := mul_nonneg (Real.sqrt_nonneg D) (Real.rpow_pos_of_pos hr expo).le
  have hf := s.base.halve hr (x-r/2)
  unfold middle
  rw [abs_le] at hi he ⊢
  constructor <;> linarith only [he.1,he.2,hi.1,hi.2,hf,hu,hp]

def point (f : ℝ → ℝ) (x : ℝ) :=
  Tendsto (fun r => middle f r x) (𝓝[>] 0) (𝓝 (f x))
def factor (D : ℝ) := 2*Real.sqrt D/(1-(1/2:ℝ)^expo)
theorem gap_pos : 0 < 1-(1/2:ℝ)^expo :=
  sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) expo_pos)
theorem factor_pos (hD : 0 < D) : 0 < factor D := div_pos (by positivity) gap_pos

theorem Strong.error (s : Strong f d D) (hr : 0 < r) (hd : r ≤ d) (hx : point f x) :
    |f x-middle f r x| ≤ factor D*r^expo := by
  have hp (n : ℕ) : 0 < Moving.scale r n := by unfold Moving.scale;positivity
  have hl (n : ℕ) : Moving.scale r n ≤ r := mul_le_of_le_one_right hr.le
    (pow_le_one₀ (by norm_num) (by norm_num))
  have hh : factor D*(1-(1/2:ℝ)^expo) = 2*Real.sqrt D := div_mul_cancel₀ _ gap_pos.ne'
  have he (n : ℕ) : |middle f (Moving.scale r n) x-middle f r x| ≤
      factor D*r^expo - factor D*(Moving.scale r n)^expo := by
    induction n with
    | zero => simp [Moving.scale]
    | succ n ih =>
      have ht := s.half (hp n) ((hl n).trans hd) x
      rw [scale_next]
      rw [abs_le] at ht ih ⊢
      constructor <;> linarith only [ht.1,ht.2,ih.1,ih.2,half_id hh (hp n)]
  apply le_of_tendsto' (((hx.comp (scale_lim hr)).sub_const _).abs)
  intro n
  exact (he n).trans (sub_le_self _ (mul_nonneg (factor_pos s.pos).le
    (Real.rpow_pos_of_pos (hp n) expo).le))

theorem Strong.compare (s : Strong f d D) (hx : point f x) (hy : point f y)
    (h : x < y) (hd : y-x ≤ d) :
    |f y-f x| ≤ (2*factor D+Real.sqrt D)*(y-x)^expo := by
  have hr := sub_pos.mpr h
  have he := s.move hr hd hr le_rfl (x-(y-x)/2)
  rw [show x-(y-x)/2+(y-x)=y-(y-x)/2 by ring] at he
  have hi := s.error hr hd hx
  have hj := s.error hr hd hy
  unfold middle at hi hj
  rw [abs_le] at hi hj he ⊢
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,he.1,he.2]

end Impact.Phase

