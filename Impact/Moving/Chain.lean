import Impact.Moving.Limit
/-! A geometric telescoping argument recovers estimates on the raw
translation difference from estimates on moving averages. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

variable {f : ℝ → ℝ} {r h p C D a b : ℝ}

theorem Held.commute (hf : Held f) (hr : 0 < r) (h x : ℝ) :
    avg (diff f h) r x = avg f r (x+h) - avg f r x := by
  unfold avg
  rw [box_int hr.le,box_int hr.le,box_int hr.le]
  have h1 := (hf.ig.comp_add_right h).intervalIntegrable (a:=x) (b:=x+r)
  have h2 := hf.ig.intervalIntegrable (a:=x) (b:=x+r)
  unfold diff
  rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_comp_add_right,
    show x+r+h=x+h+r by ring,sub_div]

theorem Held.halve (hf : Held f) (hr : 0 < r) (x : ℝ) :
    avg f r x - avg f (r/2) x = avg (diff f (r/2)) (r/2) x / 2 := by
  rw [hf.commute (half_pos hr)]
  have he := hf.box_add (half_pos hr).le (half_pos hr).le x
  rw [add_halves] at he
  unfold avg
  rw [he];field_simp;ring

theorem Held.telescope (hf : Held f) (hr : 0 < r) (h : ℝ)
    (ha : Small (avg (diff f h) r) a)
    (hb : Small (avg (diff f (r/2)) (r/2)) b) :
    Small (avg (diff f h) (r/2)) (a+b) := by
  let d := fun t => avg (diff f (r/2)) (r/2) t / 2
  have hd : Small (fun t => d t - shift d h t) b := by
    simpa only [add_halves] using hb.half.sub (hb.half.move h)
  have he : avg (diff f h) (r/2) =
      fun t => avg (diff f h) r t + (d t - shift d h t) := by
    ext t
    rw [hf.commute (half_pos hr),hf.commute hr]
    unfold shift d
    rw [←hf.halve hr,←hf.halve hr]
    ring
  rw [he];exact ha.add hd

def scale (h : ℝ) (n : ℕ) := h*(1/2:ℝ)^n

theorem scale_next (h : ℝ) (n : ℕ) : scale h (n+1) = scale h n / 2 := by
  rw [scale,scale,pow_succ];ring

theorem scale_lim (hh : 0 < h) : Tendsto (scale h) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [scale,mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul h
  · exact Eventually.of_forall fun n => show 0 < scale h n by unfold scale;positivity

theorem half_id (he : D*(1-(1/2:ℝ)^p)=C) (hr : 0 < r) :
    D*r^p - D*(r/2)^p = C*r^p := by
  rw [←he,show r/2=r*(1/2) by ring,Real.mul_rpow hr.le (by norm_num)]
  ring

theorem Held.raw (hf : Held f) (hh : 0 < h) (hd : 0 < D)
    (he : D*(1-(1/2:ℝ)^p) = C) (hb : Held (diff f h))
    (hsmall : ∀ r, 0 < r → r ≤ h → Small (avg (diff f r) r) (C*r^p)) :
    sq (diff f h) ≤ (D*h^p)^2 := by
  have hl (n : ℕ) : 0 < scale h n := by unfold scale;positivity
  have hu (n : ℕ) : scale h n ≤ h := by
    apply mul_le_of_le_one_right hh.le
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have ha (n : ℕ) :
      Small (avg (diff f h) (scale h n)) (D*h^p - D*(scale h n/2)^p) := by
    induction n with
    | zero =>
      rw [show scale h 0=h by simp [scale],half_id he hh]
      exact hsmall h hh le_rfl
    | succ n ih =>
      have hh' := hsmall _ (half_pos (hl n)) ((half_le_self (hl n).le).trans (hu n))
      rw [scale_next,show D*h^p - D*(scale h n/2/2)^p =
        D*h^p-D*(scale h n/2)^p + C*(scale h n/2)^p by
          linarith only [half_id he (half_pos (hl n))]]
      exact hf.telescope (hl n) _ ih hh'
  apply le_of_tendsto' (hb.sq_lim.comp (scale_lim hh))
  intro n
  exact ((ha n).mono (sub_le_self _ (mul_nonneg hd.le
    (Real.rpow_nonneg (half_pos (hl n)).le _)))).le

end Impact.Moving
