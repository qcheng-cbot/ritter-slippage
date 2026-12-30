import Impact.Rank.TimeCheck

/-! From signed polynomial tests to continuous field and price bounds
throughout the time panel. -/
noncomputable section
namespace Impact.Rank
open Gap Gap.Panels Packed

def pull (t i : ℝ) := amp t * baseline t * i / fieldScale
def level (t i : ℝ) := amp t * (i / fieldScale) / baseline t^3

structure Shield (l r : Site) (t : ℝ) : Prop where
  amps : Fits (leftW l.z r.z t) (rightW l.z r.z t) l.power r.power (fieldScale*amp t)
  resp : Fits (leftW l.z r.z t) (rightW l.z r.z t) l.impact r.impact (fieldScale*(pow34 t*amp t))
  price : lineW l.z r.z t l.level r.level ≤ fieldScale*level t (arc l.z r.z t l.fee r.fee)
  first : Fits (leftW l.z r.z t) (rightW l.z r.z t) l.first r.first
    (fieldScale*pull t (arc l.z r.z t l.r1 r.r1))
  second : Fits (leftW l.z r.z t) (rightW l.z r.z t) l.second r.second
    (fieldScale*pull t (arc l.z r.z t l.r2 r.r2))

variable {l r : Site} {t : ℝ} {k : ℕ}

theorem field_identity {s A B : ℝ} (i : ℝ) :
    A*(fieldScale*pull t i) *
      (↑(10^10:ℤ)*((s^40*10000000000*baseline t)*s^92)*B) =
    B*i*((s^40*10000000000*baseline t)^2*s^52*amp t*A) := by
  unfold pull
  rw [mul_div_cancel₀ _ (by norm_num [fieldScale])]
  push_cast
  ring

theorem price_identity {s A B : ℝ} (hs : 0 < s) (ha : 0 < A) (hb : 0 < B)
    (hp : 0 < baseline t) {i u : ℝ}
    (h : A*u*((s^40*10000000000*baseline t)^2*s^52*(s^40*10000000000*baseline t)^3) * B ≤
      ↑(10^30:ℤ)*(((s^40*10000000000*baseline t)^2*s^52*amp t*(B*i))*s^120)*A) :
    u ≤ fieldScale*level t i := by
  have hx : (fieldScale:ℝ)*level t i = amp t*i/baseline t^3 := by
    unfold level
    have hz : 0 < (fieldScale:ℝ) := by norm_num [fieldScale]
    field_simp
  rw [hx,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < A*B*(s^40*10000000000)^5*s^52*baseline t^2 by positivity)
  push_cast at h
  linarith only [h]

set_option maxHeartbeats 2000000
theorem pane_ok {u v : ℝ} (h : Window l.z r.z t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : Holds k u v 1 (both k) 1)
    (hz : Holds k u v 1 (affine k l.z r.z) ((T:ℝ)*fourth t))
    (ht : pane k l r (both k) (affine k l.z r.z) = true) : Shield l r t := by
  have hy := hw.sc T
  rw [mul_one,Int.cast_natCast] at hy
  obtain ⟨hn,hq⟩ := pnq (root4 h.pos.le) hz hy
  have h3 := h.pow_three hz
  have hp := shape_ok hn hq
  have hb := weight_ok h.inside hn hq
  have ho := (hp.pow 2).mul (hy.pow 52)
  have hd := delta_ok hw l.z r.z
  have he := diff3_ok hw l.z r.z
  have hf := hb.mul he
  have ha := hf.sc fieldScale
  have hm := (((hp.mul (hy.pow 92)).sc (10^10)).mul hd)
  have hP := baseline_pos t h.inside
  have hT := Tpos
  have hS := h.span_pos
  have hE := span3_pos h.ord
  simp only [pane,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨ht,hr⟩,hh⟩,h1⟩,h2⟩ := ht
  constructor
  · have hg := fence_ok hu hv ((cubic_ok h hw h3 _ _).mul ho) ha
      ((cubic_ok h hw h3 _ _).mul ho) ht
    rw [Int.cast_natCast] at hg
    have H : 0 < span3 l.z r.z * ((T:ℝ)^40*10000000000*baseline t)^2*(T:ℝ)^52 := by positivity
    rw [fits_iff]
    unfold lineW at hg
    constructor <;> apply le_of_mul_le_mul_left _ H <;> linarith only [hg.1,hg.2]
  · have ho := ho.mul (hy.pow 3)
    have hg := fence_ok hu hv ((cubic_ok h hw h3 _ _).mul ho) (ha.mul h3)
      ((cubic_ok h hw h3 _ _).mul ho) hr
    rw [Int.cast_natCast,cube_eq] at hg
    have H : 0 < span3 l.z r.z * ((T:ℝ)^40*10000000000*baseline t)^2*(T:ℝ)^52*(T:ℝ)^3 := by positivity
    rw [fits_iff]
    unfold lineW at hg
    constructor <;> apply le_of_mul_le_mul_left _ H <;> linarith only [hg.1,hg.2]
  · have hl := (((hb.mul (line_ok h hw hn l.fee r.fee)).mul (hy.pow 120)).sc (10^30)).mul he
    have hu' := ((cubic_ok h hw h3 l.level r.level).mul (ho.mul (hp.pow 3))).mul hd
    have hj := sub_nonneg.mp ((hl.sub hu').nonneg hu hv hh)
    simp only [Int.cast_natCast] at hj
    exact price_identity hT hE hS hP hj
  · exact band3_ok h hu hv hw h3 hn hm hf h1 (by positivity) (field_identity _)
  exact band3_ok h hu hv hw h3 hn hm hf h2 (by positivity) (field_identity _)

theorem shield (h : Window l.z r.z t) (ht : clear l r = true) : Shield l r t := by
  obtain ⟨hl,hr⟩ := h.range (Real.rpow_pos_of_pos h.pos _ : 0 < fourth t) (root4 h.pos.le)
  obtain ⟨u,v,hu,hv,hw,hz⟩ := coordinates 7200 h.ord hl hr
  exact pane_ok h hu hv hw hz ht

end Impact.Rank
