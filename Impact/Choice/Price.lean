import Impact.Choice.Variation
/-! The balance multiplier comes from a one-dimensional separation.
No multiplier theorem or differentiability of a minimizer is assumed. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

def single (z : ℝ) : Mix :=
  if hz : 0 ≤ z then ⟨⟨1,z,zero_le_one,hz⟩,⟨0,0,le_rfl,le_rfl⟩,by norm_num⟩
  else ⟨⟨0,0,le_rfl,le_rfl⟩,⟨1,-z,zero_le_one,neg_nonneg.mpr (le_of_not_ge hz)⟩,by norm_num⟩

theorem single_fields (z : ℝ) :
    (single z).x = z*|z| ∧ (single z).z = z ∧ (single z).cost = z^4 + z^2 := by
  unfold single
  split
  next h =>
    simp only [Mix.cost,Mix.a,Mix.b,Mix.x,Mix.z,Side.p,Side.q,Side.e,abs_of_nonneg h]
    constructor;· ring
    constructor <;> ring
  next h =>
    simp only [Mix.cost,Mix.a,Mix.b,Mix.x,Mix.z,Side.p,Side.q,Side.e,abs_of_neg (lt_of_not_ge h)]
    constructor;· ring
    constructor <;> ring

namespace Plan

def steady (w : Mix) : Plan :=
  ofBook (m:=fun _ => w) (M:=max w.buy.z w.sell.z)
    ⟨w.buy.zn.trans (le_max_left _ _),
     ⟨measurable_const,measurable_const,fun _ => le_max_left _ _,fun _ => w.buy_le⟩,
     ⟨measurable_const,measurable_const,fun _ => le_max_right _ _,fun _ => w.sell_le⟩⟩

theorem steady_vol (z : ℝ) : (steady (single z)).vol = z*|z| := by
  change unit.mass (fun _ => (single z).x) = _
  rw [Cell.mass_const,unit_len,one_mul,(single_fields _).1]

theorem Best.multiplier {m : Plan} (h : m.Best) :
    ∃ L : ℝ, ∀ v : Plan, drift m m ≤ drift m v + L * v.vol := by
  let rate (v : Plan) := (drift m m - drift m v) / v.vol
  let S := {r | ∃ u : Plan, 0 < u.vol ∧ r = rate u}
  have hp : 0 < (steady (single 1)).vol := by rw [steady_vol];norm_num
  have hn : (steady (single (-1))).vol < 0 := by rw [steady_vol];norm_num
  have hS : S.Nonempty := ⟨_,_,hp,rfl⟩
  have hib {v : Plan} (hv : v.vol < 0) : ∀ r ∈ S, r ≤ rate v := by
    rintro r ⟨u,hu,rfl⟩
    exact h.compare hu hv
  refine ⟨sSup S,fun v => ?_⟩
  rcases lt_trichotomy 0 v.vol with hv|hv|hv
  · have hb : BddAbove S := ⟨_,hib hn⟩
    have hr : rate v ≤ sSup S := le_csSup hb ⟨v,hv,rfl⟩
    linarith only [(div_le_iff₀ hv).mp hr]
  · rw [←hv,mul_zero,add_zero]
    exact h.first hv.symm
  · have hr : sSup S ≤ rate v := csSup_le hS (hib hv)
    linarith only [(le_div_iff_of_neg hv).mp hr]

open Classical in
theorem patch (v : Plan) (w : Mix) {S : Set ℝ} (hs : MeasurableSet S) :
    ∃ u : Plan, (∀ t ∈ S, u.x t = w.x ∧ u.z t = w.z ∧ u.c t = w.cost) ∧
      ∀ t ∉ S, u.x t = v.x t ∧ u.z t = v.z t ∧ u.c t = v.c t := by
  obtain ⟨M,m,b,hx,hz,hc⟩ := v.ok
  let y := fun t => if t ∈ S then w else m t
  let D := M+w.buy.z+w.sell.z
  have hw := w.buy.zn
  have hv := w.sell.zn
  have hm := b.nn
  have hy : Book D y := by
    refine ⟨by unfold D;positivity,⟨?_,?_,?_,fun t => (y t).buy_le⟩,
      ⟨?_,?_,?_,fun t => (y t).sell_le⟩⟩
    · simp only [y,apply_ite (fun x : Mix => x.buy.z)]
      exact Measurable.ite hs measurable_const b.buy.measZ
    · simp only [y,apply_ite (fun x : Mix => x.buy.d)]
      exact Measurable.ite hs measurable_const b.buy.measD
    · intro t
      unfold y D;split <;> linarith [b.buy.cap t]
    · simp only [y,apply_ite (fun x : Mix => x.sell.z)]
      exact Measurable.ite hs measurable_const b.sell.measZ
    · simp only [y,apply_ite (fun x : Mix => x.sell.d)]
      exact Measurable.ite hs measurable_const b.sell.measD
    · intro t
      unfold y D;split <;> linarith [b.sell.cap t]
  let c := fun t => if t ∈ S then w.cost else v.c t
  have hn : Nice c := by
    obtain ⟨C,hC⟩ := v.nc
    refine ⟨max |w.cost| C,Measurable.ite hs measurable_const hC.meas,fun t => ?_⟩
    unfold c;split
    · exact le_max_left _ _
    · exact (hC.bound t).trans (le_max_right _ _)
  have hk (t) : (y t).cost ≤ c t := by unfold y c;split;exact le_rfl;exact hc t
  refine ⟨⟨X y,Z y,c,⟨_,_,hy,rfl,rfl,hk⟩,hn⟩,?_,?_⟩
  · intro t ht
    simp [X,Z,y,c,ht]
  · intro t ht
    simp [hx,hz,X,Z,y,c,ht]

end Plan
end Impact.Choice
