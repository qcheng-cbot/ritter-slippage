import Impact.Kernel
/-!
A lower step kernel whose nonnegative remainder has both marginal
integrals at most F(2h). The estimate is valid for arbitrary partitions.
-/

noncomputable section
open Set MeasureTheory
namespace Impact


def low (c d : Cell) := if d.b ≤ c.a then G (c.b-d.a) else 0

theorem low_nn (c d : Cell) : 0 ≤ low c d := by
  unfold low
  split
  · exact G_nn _
  · exact le_rfl

theorem low_le (c d : Cell) (t : ℝ) (ht : t ∈ c.dom) (u : ℝ) (hu : u ∈ d.dom) :
    low c d ≤ G (t-u) := by
  unfold low
  split
  next h =>
    exact G_anti (sub_pos.mpr ((hu.2.trans h).trans_lt ht.1)) (sub_le_sub ht.2 hu.1.le)
  next => exact G_nn _

variable {ι : Type} [Fintype ι] {h : ℝ}

namespace Tiles

def Mesh {c : Cell} (p : Tiles c ι) (h : ℝ) := ∀ i, (p.cell i).len ≤ h

theorem prior {c : Cell} (p : Tiles c ι) (i j : ι) {u t : ℝ}
    (hu : u ∈ (p.cell i).dom) (ht : t ∈ (p.cell j).dom) (hut : u < t)
    (hij : i ≠ j) : (p.cell i).b ≤ (p.cell j).a := by
  by_contra! h
  let z := min (p.cell i).b (p.cell j).b
  have hi : z ∈ (p.cell i).dom :=
    ⟨lt_min (p.cell i).lt ((hu.1.trans hut).trans_le ht.2), min_le_left _ _⟩
  have hj : z ∈ (p.cell j).dom := ⟨lt_min h (p.cell j).lt, min_le_right _ _⟩
  exact hij ((p.cover z (p.inside i hi)).unique hi hj)

theorem major (p : Grid ι) (l : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) (hl : ∀ i, 0 ≤ l i) (f : ℝ → ℝ) (hf : IntegrableOn f unit.dom)
    (hle : ∀ i, ∀ x ∈ (p.cell i).dom, x ∈ Ioc a b → f x ≤ l i) :
    (∫ x in a..b, f x) ≤ ∑ i, l i * (p.cell i).len := by
  have hs : Ioc a b ⊆ unit.dom := Ioc_subset_Ioc ha hb
  let g := (Ioc a b).indicator f
  have hg : IntegrableOn g unit.dom := hf.indicator measurableSet_Ioc
  have he : unit.mass g = ∫ x in a..b, f x := by
    rw [Cell.mass,show g = _ from rfl, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right hs, intervalIntegral.integral_of_le hab]
  rw [← he, ← p.sum_mass g hg]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm, ← Cell.mass_const]
  apply setIntegral_mono_on (hg.mono_set (p.inside i)) ((p.cell i).intg continuous_const)
      (p.cell i).meas
  intro x hx
  by_cases hx' : x ∈ Ioc a b
  · rw [show g x = f x from indicator_of_mem hx' f]
    exact hle i x hx hx'
  · rw [show g x = 0 from indicator_of_notMem hx' f]
    exact hl _

variable (p : Grid ι)

theorem row_bound (hp : p.Mesh h) (i : ι) {t : ℝ} (ht : t ∈ (p.cell i).dom) :
    unit.mass (fun u => G (t-u)) - ∑ j, low (p.cell i) (p.cell j) * (p.cell j).len ≤ F (2*h) := by
  have hi : 0 ≤ (p.cell i).a := (p.ends i).1
  have hb : (p.cell i).b ≤ 1 := (p.ends i).2
  have h0 := (p.cell i).pos.le.trans (hp i)
  have hh := p.major (fun j => low (p.cell i) (p.cell j)) le_rfl
    ((p.cell i).lt.le.trans hb) hi (fun _ => low_nn _ _)
    (fun u => G ((p.cell i).b + h - u)) (G_intL unit _) (by
      intro j u hu hu'
      have hji : j ≠ i := by
        rintro rfl
        exact hu.1.not_ge hu'.2
      have he := p.prior j i hu ht (hu'.2.trans_lt ht.1) hji
      dsimp only
      rw [low, if_pos he]
      have hj := hp j
      unfold Cell.len at hj
      exact G_anti (sub_pos.mpr (((p.cell j).lt.trans_le he).trans (p.cell i).lt))
        (by linarith [hu.2]))
  rw [intervalIntegral.integral_comp_sub_left, G_int,sub_zero] at hh
  rw [row,show unit.a = 0 from rfl,show unit.b = 1 from rfl, sub_zero,
    F_zero (sub_nonpos.mpr (ht.2.trans hb)), sub_zero]
  have hh' := hp i
  unfold Cell.len at hh'
  linarith [F_mono (show t ≤ (p.cell i).b + h by linarith [ht.2]),
    F_mono (show (p.cell i).b+h-(p.cell i).a ≤ 2*h by linarith)]

theorem col_bound (hp : p.Mesh h) (j : ι) {u : ℝ} (hu : u ∈ (p.cell j).dom) :
    unit.mass (fun t => G (t-u)) - ∑ i, low (p.cell i) (p.cell j) * (p.cell i).len ≤ F (2*h) := by
  have hj : 0 ≤ (p.cell j).a := (p.ends j).1
  have hb : (p.cell j).b ≤ 1 := (p.ends j).2
  have h0 := (p.cell j).pos.le.trans (hp j)
  have hh := p.major (fun i => low (p.cell i) (p.cell j))
    (hj.trans (p.cell j).lt.le) le_rfl hb (fun _ => low_nn _ _)
    (fun t => G (t - ((p.cell j).a - h))) (G_intR unit _) (by
      intro i t ht ht'
      have hji : j ≠ i := by
        rintro rfl
        exact ht'.1.not_ge ht.2
      have he := p.prior j i hu ht (hu.2.trans_lt ht'.1) hji
      dsimp only
      rw [low, if_pos he]
      have hi := hp i
      unfold Cell.len at hi
      exact G_anti (sub_pos.mpr (((p.cell j).lt.trans_le he).trans (p.cell i).lt))
        (by linarith [ht.1]))
  rw [intervalIntegral.integral_comp_sub_right, G_int] at hh
  rw [col,show unit.a = 0 from rfl,show unit.b = 1 from rfl,
    F_zero (sub_nonpos.mpr (hj.trans hu.1.le)), sub_zero]
  have hh' := hp j
  unfold Cell.len at hh'
  linarith [F_mono (show 1-u ≤ 1-((p.cell j).a-h) by linarith [hu.1]),
    F_mono (show (p.cell j).b-((p.cell j).a-h) ≤ 2*h by linarith)]

end Tiles
end Impact
