import Impact.Choice.Mixing
/-! An ordinary bounded measurable rate is an admissible pure schedule. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

open Strict

def ordinary (v : ℝ → ℝ) (t : ℝ) := single (root (v t))

theorem ordinary_fields (v : ℝ → ℝ) :
    X (ordinary v) = v ∧ Z (ordinary v) = (fun t => root (v t)) ∧
    square (ordinary v) = (fun t => v t^2) ∧ volumeRate (ordinary v) = (fun t => |v t|) ∧
    ∀ t, Pure (ordinary v t) := by
  have hr (t : ℝ) : root (v t) * |root (v t)| = v t := by
    rcases le_total 0 (v t) with h|h
    · rw [root_pos h,abs_of_nonneg (Real.sqrt_nonneg _),Real.mul_self_sqrt h]
    · rw [root_neg h,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _),neg_mul,
        Real.mul_self_sqrt (neg_nonneg.mpr h),neg_neg]
  have hs (t : ℝ) : square (ordinary v) t = v t^2 ∧ volumeRate (ordinary v) t = |v t| ∧
      Pure (ordinary v t) := by
    have hh : root (v t)^4 = v t^2 := by
      rw [show (4:ℕ)=2*2 from rfl,pow_mul,root_sq,sq_abs]
    unfold square volumeRate ordinary single
    split <;> simp [Mix.a,Mix.b,Pure,Side.e,Side.p,hh,root_sq]
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,neg_sq,root_sq,sq_abs]
  refine ⟨funext fun t => (single_fields _).1.trans (hr t),
    funext fun _ => (single_fields _).2.1,funext fun t => (hs t).1,
    funext fun t => (hs t).2.1,fun t => (hs t).2.2⟩

theorem ordinary_schedule {M : ℝ} {v : ℝ → ℝ} (hv : Relax.Field M v) (hb : unit.mass v = 0) :
    Schedule (Real.sqrt M) (ordinary v) := by
  let z := fun t => root (v t)
  have hz : Measurable z := root_cont.measurable.comp hv.meas
  have hS := measurableSet_le (measurable_const (a:=(0:ℝ))) hz
  have hh (t : ℝ) : |z t| ≤ Real.sqrt M := by
    rw [←Real.sqrt_sq_eq_abs]
    unfold z
    rw [root_sq]
    exact Real.sqrt_le_sqrt (hv.bound _)
  have u (t) : (ordinary v t).buy.z = if 0 ≤ z t then z t else 0 := by
    unfold ordinary single z;split <;> rfl
  have w (t) : (ordinary v t).sell.z = if 0 ≤ z t then 0 else -z t := by
    unfold ordinary single z;split <;> rfl
  have u' (t) : (ordinary v t).buy.d = if 0 ≤ z t then 1 else 0 := by
    unfold ordinary single z;split <;> rfl
  have w' (t) : (ordinary v t).sell.d = if 0 ≤ z t then 0 else 1 := by
    unfold ordinary single z;split <;> rfl
  refine ⟨⟨?_,?_,?_,fun _ => (ordinary v _).buy_le⟩,
    ⟨?_,?_,?_,fun _ => (ordinary v _).sell_le⟩,by rwa [(ordinary_fields _).1]⟩
  · simp only [u];exact Measurable.ite hS hz measurable_const
  · simp only [u'];exact Measurable.ite hS measurable_const measurable_const
  · intro t;rw [u];split
    · exact (le_abs_self _).trans (hh _)
    · exact Real.sqrt_nonneg _
  · simp only [w];exact Measurable.ite hS measurable_const hz.neg
  · simp only [w'];exact Measurable.ite hS measurable_const measurable_const
  · intro t;rw [w];split
    · exact Real.sqrt_nonneg _
    · exact (neg_le_abs _).trans (hh _)

theorem ordinary_strict {v : ℝ → ℝ} (hv : Nice v) (hb : unit.mass v = 0) (hn : 0 < size v) :
    0 < impact v + threshold*expense v := by
  obtain ⟨hx,hz,ha,he,hp⟩ := ordinary_fields v
  obtain ⟨M,hM⟩ := hv
  have hh := strict_pure (ordinary_schedule hM hb) (by rw [B,he];exact hn) (Eventually.of_forall hp)
  rw [I,A,B,hx,hz,ha,he] at hh
  exact hh

end Impact.Choice
