import Impact.Gap.Edge
/-!
Bias control on each segment. The gain-weighted mean of the shifted
earlier knots is at most the current time. The base-weighted mean of
the later knots is at least the current time.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

theorem base_nn (u : Node) : 0 ≤ u.base := by
  have := Tpos
  unfold Node.base
  positivity

theorem gain_nn (u : Node) : 0 ≤ u.gain := div_nonneg (Nat.cast_nonneg _) Jpos.le

theorem base_eq (u : Node) : u.base = pow34 u.tick := by
  have ht := Tpos
  unfold Node.base Node.tick time
  have hn : 0 ≤ (u.z:ℝ)/T := by positivity
  rw [pow34,←Real.rpow_natCast_mul hn,show ↑(4:ℕ)*(3/4:ℝ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast]

variable {u v : Node} {t : ℝ} {r : ℕ}

theorem blend_mono (ht : t ∈ Ioc u.tick v.tick) {a b c e : ℝ} (ha : a ≤ c) (hb : b ≤ e) :
    blend u v t a b ≤ blend u v t c e :=
  add_le_add (mul_le_mul_of_nonneg_left ha (weights ht).1)
    (mul_le_mul_of_nonneg_left hb (weights ht).2)

theorem blend_nn (ht : t ∈ Ioc u.tick v.tick) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ blend u v t a b :=
  add_nonneg (mul_nonneg (weights ht).1 ha) (mul_nonneg (weights ht).2 hb)

theorem base_cap (h : Adj u v) (ht : t ∈ Ioc u.tick v.tick) :
    blend u v t u.base v.base ≤ pow34 t := by
  have h0 : 0 < t := (time_nn u.z).trans_lt ht.1
  let z := fourth t
  have hp : 0 < z := Real.rpow_pos_of_pos h0 _
  have he : z * pow34 t = t := by
    rw [←root3 h0.le]
    exact (show z * fourth t ^ 3 = fourth t ^ 4 by unfold z; ring).trans (root4 h0.le)
  have ha := tangent z (show 0 ≤ u.tick from time_nn u.z)
  have hb := tangent z (show 0 ≤ v.tick from time_nn v.z)
  have hf : z^4 = t := root4 h0.le
  rw [hf,←base_eq] at ha hb
  have hc := blend_time h t
  unfold blend at hc ⊢
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left ha (weights ht).1,
    mul_le_mul_of_nonneg_left hb (weights ht).2,he,hc,congrArg (fun a => a*t) (unity h t)]

theorem base_bias (h : Adj u v) (ht : t ∈ Ioc u.tick v.tick) :
    0 ≤ blend u v t (u.base*(u.tick-t)) (v.base*(v.tick-t)) := by
  have he : u.base ≤ v.base :=
    pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) Tpos.le)
      (div_le_div_of_nonneg_right (by exact_mod_cast h.lt.le) Tpos.le) 3
  rw [h.blend_num]
  apply div_nonneg _ (sub_nonneg.mpr h.tick_lt.le)
  linarith only [mul_nonneg (sub_nonneg.mpr he)
    (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1.le))]

theorem bias_scaled (h : Adj u v) :
    v.gain*v.mean ≤ v.gain*u.tick + (v.tick-u.tick)*u.gain := by
  have he : (v.a:ℝ)*v.y ≤ v.a*(↑(u.z^4):ℝ) +
      ((↑(v.z^4):ℝ) - ↑(u.z^4))*(u.a:ℝ) := by
    rw [←Nat.cast_sub (Nat.pow_le_pow_left h.lt.le _)]
    exact_mod_cast h.bias
  rw [←time_scaled,←time_scaled] at he
  have hs := Spos
  have hj := Jpos
  unfold Node.gain Node.mean Node.tick
  field_simp
  linarith only [he]

theorem mean_le {n : ℕ} (h : Bounds n u) : u.mean ≤ u.tick := by
  rw [Node.mean,div_le_iff₀' Spos,Node.tick,time_scaled]
  exact_mod_cast h.down

theorem gain_bias {n : ℕ} (h : Adj u v) (hu : Bounds n u) (hv : Bounds n v)
    (ht : t ∈ Ioc u.tick v.tick) :
    blend u v t (u.gain*(u.mean-t)) (v.gain*(v.mean-t)) ≤ 0 := by
  rw [h.blend_num]
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr h.tick_lt.le)
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mean_le hu) (gain_nn u))
    (sub_nonneg.mpr ht.2)
  rcases le_total v.gain u.gain with he|he
  · have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mean_le hv) (gain_nn v))
      (sub_nonneg.mpr ht.1.le)
    linarith only [ha,hb,mul_le_mul_of_nonneg_right he
      (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1.le))]
  · linarith only [ha,mul_le_mul_of_nonneg_left (bias_scaled h) (sub_nonneg.mpr ht.1.le),
      mul_le_mul_of_nonneg_right he (sq_nonneg (t-u.tick))]

theorem base_tangent (h : Adj u v) (ht : t ∈ Ioc u.tick v.tick) (hr : 0 < r)
    (e y : ℝ) :
    blend u v t (u.base*rate r e u.tick y) (v.base*rate r e v.tick y) ≤
      blend u v t u.base v.base * rate r e t y := by
  have hh := mul_nonneg (pre_pos hr).le (base_bias h ht)
  unfold blend at hh ⊢
  unfold rate
  linarith only [hh]

theorem gain_tangent {n : ℕ} (h : Adj u v) (hu : Bounds n u) (hv : Bounds n v)
    (ht : t ∈ Ioc u.tick v.tick) (hr : 0 < r) (e y : ℝ) :
    blend u v t (u.gain*rate r e y u.mean) (v.gain*rate r e y v.mean) ≤
      blend u v t u.gain v.gain * rate r e y t := by
  have hh := mul_le_mul_of_nonneg_left (gain_bias h hu hv ht) (pre_pos hr).le
  unfold blend at hh ⊢
  unfold rate
  linarith only [hh]

end Panels
end Impact.Gap
