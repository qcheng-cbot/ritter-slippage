import Impact.Floor.Blend
noncomputable section
open MeasureTheory
namespace Impact.Floor
open Phase Mesh
open Choice Filter Topology
variable {n : ℕ} {s : ℝ} {p : Grid (Fin n)} {w : Fin n → Mix}

def drift (p : Grid (Fin n)) (s : ℝ) (w u : Fin n → Mix) :=
  pairCost p w u + pairCost p u w + s*p.D u

theorem Champion.fee (hw : Champion p s w) : 0 < s := by linarith only [hw.low]

theorem Champion.first (hw : Champion p s w) (v : Fin n → Mix) (hv : net p v=0) :
    drift p s w w ≤ drift p s w v := by
  let g := fun x => drift p s w v - drift p s w w +
    x*(pairCost p v v+pairCost p w w-pairCost p v w-pairCost p w v)
  have hn : net p w = 0 := hw.bal
  have hc : Continuous g := by unfold g; fun_prop
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 ≤ g x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with x hx hx'
    have hp : 0 < x := hx
    have he : Portion (1-x) x := ⟨sub_nonneg.mpr (show x < 1 from hx').le,hp.le,by ring⟩
    have hb : net p (merge he w v)=0 := by rw [net_merge,hn,hv];ring
    have ht := hw.safe _ hb
    have hd := mul_le_mul_of_nonneg_left (D_merge (p:=p) he w v) hw.fee.le
    rw [←own,left_merge,right_merge,right_merge] at ht
    have hz := hw.zero
    rw [←own] at hz
    apply nonneg_of_mul_nonneg_right _ hp
    unfold g drift
    linarith only [ht,hd,hz]
  have h0 : 0 ≤ g 0 := ge_of_tendsto hc.continuousWithinAt hh
  simpa only [g,zero_mul,add_zero,sub_nonneg] using h0

theorem drift_merge (p : Grid (Fin n)) {a b : ℝ} (he : Portion a b) (hs : 0 ≤ s)
    (w u v : Fin n → Mix) :
    drift p s w (merge he u v) ≤ a*drift p s w u + b*drift p s w v := by
  rw [drift,left_merge,right_merge,drift,drift]
  linarith only [mul_le_mul_of_nonneg_left (D_merge (p:=p) he u v) hs]

theorem Champion.compare (hw : Champion p s w) {u v : Fin n → Mix}
    (hu : 0 < net p u) (hv : net p v < 0) :
    (drift p s w w - drift p s w u) / net p u ≤ (drift p s w w - drift p s w v) / net p v := by
  have hp : 0 < net p u-net p v := sub_pos.mpr (hv.trans hu)
  have ht : Portion (-net p v/(net p u-net p v)) (net p u/(net p u-net p v)) :=
    ⟨div_nonneg (neg_nonneg.mpr hv.le) hp.le, div_nonneg hu.le hp.le,
      by rw [←add_div,div_eq_iff hp.ne']; ring⟩
  have hz : net p (merge ht u v) = 0 := by
    rw [net_merge];field_simp;ring
  have hh := (hw.first _ hz).trans (drift_merge p ht hw.fee.le w u v)
  rw [div_le_iff₀ hu,div_mul_eq_mul_div,le_div_iff_of_neg hv]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,le_div_iff₀ hp] at hh
  linarith only [hh]

theorem Champion.multiplier (hw : Champion p s w) :
    ∃ L : ℝ, ∀ v : Fin n → Mix, drift p s w w ≤ drift p s w v + L*net p v := by
  let rate (v : Fin n → Mix) := (drift p s w w - drift p s w v) / net p v
  let S := {r | ∃ u, 0 < net p u ∧ r = rate u}
  have hp : 0 < net p (fun _ => single 1) := by rw [fixed];norm_num
  have hn : net p (fun _ => single (-1)) < 0 := by rw [fixed];norm_num
  have hS : S.Nonempty := ⟨_,_,hp,rfl⟩
  have hib {v : Fin n → Mix} (hv : net p v < 0) : ∀ r ∈ S, r ≤ rate v := by
    rintro r ⟨u,hu,rfl⟩
    exact hw.compare hu hv
  refine ⟨sSup S,fun v => ?_⟩
  rcases lt_trichotomy 0 (net p v) with hv|hv|hv
  · have hb : BddAbove S := ⟨_,hib hn⟩
    have hr : rate v ≤ sSup S := le_csSup hb ⟨v,hv,rfl⟩
    linarith only [(div_le_iff₀ hv).mp hr]
  · rw [←hv,mul_zero,add_zero]
    exact hw.first v hv.symm
  · have hr : sSup S ≤ rate v := csSup_le hS (hib hv)
    linarith only [(le_div_iff_of_neg hv).mp hr]

end Impact.Floor
