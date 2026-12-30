import Impact.Moving.Chain
/-! If the energy of a translation difference is O(h^(1+b)),
its square integral is O(h^(b+1/4)). -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

theorem Held.gain {f : ℝ → ℝ} {C b d : ℝ} (hf : Held f) (hc : 0 < C) (hb : 0 ≤ b)
    (he : ∀ h, 0 < h → h ≤ d → Held (diff f h) ∧ energy (diff f h) ≤ C*h^(1+b)) :
    ∃ D : ℝ, 0 < D ∧ ∀ h, 0 < h → h ≤ d → sq (diff f h) ≤ D*h^(b+1/4) := by
  let p := (b+1/4)/2
  have hp : 0 < p := by unfold p;positivity
  let A := Real.sqrt (13*C)
  have ha : 0 < A := by unfold A;positivity
  let B := 1-(1/2:ℝ)^p
  have hu : 0 < B := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hp)
  let D := A/B
  have hd := div_pos ha hu
  refine ⟨D^2,sq_pos_of_pos hd,fun h hh hδ => ?_⟩
  have hs (r : ℝ) (hr : 0 < r) (hu' : r ≤ h) :
      Small (avg (diff f r) r) (A*r^p) := by
    obtain ⟨ht,hl⟩ := he r hr (hu'.trans hδ)
    apply ht.avg_small hr (mul_pos ha (Real.rpow_pos_of_pos hr _))
    have ha2 : A^2 = 13*C := Real.sq_sqrt (by positivity)
    have heq : r^(1+b) = r^(3/4:ℝ) * (r^p)^2 := by
      rw [← Real.rpow_mul_natCast hr.le,←Real.rpow_add hr]
      congr 1;unfold p;push_cast;ring
    rw [mul_pow,ha2]
    rw [heq] at hl
    linarith only [hl]
  have hx := hf.raw hh hd (div_mul_cancel₀ A hu.ne') (he h hh hδ).1 hs
  have hd2 : (h^p)^2 = h^(b+1/4) := by
    rw [←Real.rpow_mul_natCast hh.le]
    congr 1;unfold p;push_cast;ring
  rw [mul_pow,hd2] at hx
  exact hx

end Impact.Moving
