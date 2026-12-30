import Impact.Choice.Blend
/-! The cost is quadratic plus linear along each segment.
A balanced competitor cannot have a negative first variation. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

namespace Plan
variable {a b : ℝ}

def drift (m v : Plan) := harm m v + harm v m + threshold*v.fuel

theorem vol_blend (h : Portion a b) (v w : Plan) :
    (h.blend v w).vol = a*v.vol + b*w.vol := v.nx.masseq w.nx

theorem fuel_blend (h : Portion a b) (v w : Plan) :
    (h.blend v w).fuel = a*v.fuel + b*w.fuel := v.nc.masseq w.nc

theorem harm_left (h : Portion a b) (u v w : Plan) :
    harm (h.blend v w) u = a*harm v u + b*harm w u := by
  unfold harm form
  rw [←integral_const_mul,←integral_const_mul,
    ← integral_add ((v.nx.form_ig u.nz).const_mul a) ((w.nx.form_ig u.nz).const_mul b)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [integrand,Portion.blend]
  ring

theorem harm_right (h : Portion a b) (u v w : Plan) :
    harm u (h.blend v w) = a*harm u v + b*harm u w := by
  unfold harm form
  rw [←integral_const_mul,←integral_const_mul,
    ← integral_add ((u.nx.form_ig v.nz).const_mul a) ((u.nx.form_ig w.nz).const_mul b)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [integrand,Portion.blend]
  ring

theorem drift_blend (h : Portion a b) (u v w : Plan) :
    drift u (h.blend v w) = a*drift u v + b*drift u w := by
  rw [drift,harm_left,harm_right,fuel_blend]
  unfold drift;ring

def Best (m : Plan) := m.vol = 0 ∧ m.value = 0

theorem Best.first {m : Plan} (h : m.Best) {v : Plan} (hv : v.vol = 0) :
    drift m m ≤ drift m v := by
  let g := fun x => drift m v - drift m m + x * (harm v v + harm m m - harm v m - harm m v)
  have hc : Continuous g := by unfold g;fun_prop
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ g x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with x hx hx'
    have hp : 0 < x := hx
    have he : Portion (1-x) x := ⟨sub_nonneg.mpr (show x < 1 from hx').le,hp.le,by ring⟩
    have hs := (he.blend m v).safe (by rw [vol_blend,h.1,hv];ring)
    have hr : (he.blend m v).value = m.value + x * g x := by
      simp only [value,harm_left,harm_right,fuel_blend,g,drift];ring
    rw [hr,h.2,zero_add] at hs
    exact nonneg_of_mul_nonneg_right hs hp
  have h0 : 0 ≤ g 0 := ge_of_tendsto (hc.continuousWithinAt) hh
  simpa only [g,zero_mul,add_zero,sub_nonneg] using h0

theorem Best.compare {m : Plan} (h : m.Best) {u v : Plan}
    (hu : 0 < u.vol) (hv : v.vol < 0) :
    (drift m m - drift m u) / u.vol ≤ (drift m m - drift m v) / v.vol := by
  have hp : 0 < u.vol-v.vol := sub_pos.mpr (hv.trans hu)
  have hw : Portion (-v.vol/(u.vol-v.vol)) (u.vol/(u.vol-v.vol)) :=
    ⟨div_nonneg (neg_nonneg.mpr hv.le) hp.le, div_nonneg hu.le hp.le,
      by rw [←add_div,div_eq_iff hp.ne']; ring⟩
  have hz : (hw.blend u v).vol = 0 := by
    rw [vol_blend];field_simp;ring
  have hh := h.first hz
  rw [drift_blend] at hh
  rw [div_le_iff₀ hu,div_mul_eq_mul_div,le_div_iff_of_neg hv]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,le_div_iff₀ hp] at hh
  linarith only [hh]

end Plan
end Impact.Choice
