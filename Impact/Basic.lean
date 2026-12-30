import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
/-!
Finite interval partitions of the unit interval. We always integrate with Lebesgue
measure. Half-open cells avoid double-counting at common endpoints.
-/
noncomputable section
open Set MeasureTheory
namespace Impact

structure Cell where
  a : ℝ
  b : ℝ
  lt : a < b

namespace Cell

def len (c : Cell) := c.b - c.a

def dom (c : Cell) := Ioc c.a c.b

def closed (c : Cell) := Icc c.a c.b

def mass (c : Cell) (f : ℝ → ℝ) : ℝ := ∫ x in c.dom, f x

theorem pos (c : Cell) : 0 < c.len := sub_pos.mpr c.lt
theorem sub (c : Cell) : c.dom ⊆ c.closed := Ioc_subset_Icc_self
theorem meas (c : Cell) : MeasurableSet c.dom := measurableSet_Ioc

theorem intg (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f c.dom :=
  hf.integrableOn_Icc.mono_set c.sub

theorem mass_const (c : Cell) (d : ℝ) : c.mass (fun _ => d) = c.len * d := by
  rw [mass, dom, setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr c.lt.le)]
  rfl

theorem mass_eq (c : Cell) (f : ℝ → ℝ) :
    c.mass f = ∫ x in c.a..c.b, f x := (intervalIntegral.integral_of_le c.lt.le).symm

theorem mass_mono (c : Cell) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ c.dom, f x ≤ g x) : c.mass f ≤ c.mass g :=
  setIntegral_mono_on (c.intg hf) (c.intg hg) c.meas h

theorem mass_nn (c : Cell) {f : ℝ → ℝ} (h : ∀ x ∈ c.dom, 0 ≤ f x) : 0 ≤ c.mass f :=
  setIntegral_nonneg c.meas h

theorem mass_mul (c : Cell) (b : ℝ) (f : ℝ → ℝ) :
    c.mass (fun x => b * f x) = b * c.mass f := integral_const_mul _ _

theorem mass_add (c : Cell) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    c.mass (fun x => f x + g x) = c.mass f + c.mass g :=
  integral_add (c.intg hf) (c.intg hg)

theorem mass_sub (c : Cell) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    c.mass (fun x => f x - g x) = c.mass f - c.mass g :=
  integral_sub (c.intg hf) (c.intg hg)

theorem mass_congr (c : Cell) {f g : ℝ → ℝ} (h : ∀ x ∈ c.dom, f x = g x) :
    c.mass f = c.mass g :=
  setIntegral_congr_fun c.meas h

end Cell

def unit : Cell := ⟨0, 1, zero_lt_one⟩

@[simp] theorem unit_len : unit.len = 1 := by simp [Cell.len,unit]

/-- A partition into finitely many intervals of positive length. -/
structure Tiles (c : Cell) (ι : Type) [Fintype ι] where
  cell : ι → Cell
  inside : ∀ i, (cell i).dom ⊆ c.dom
  cover : ∀ x ∈ c.dom, ∃! i, x ∈ (cell i).dom

abbrev Grid (ι : Type) [Fintype ι] := Tiles unit ι

namespace Tiles
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c : Cell}

theorem sum_mass (p : Tiles c ι) (f : ℝ → ℝ) (hf : IntegrableOn f c.dom) :
    ∑ i, (p.cell i).mass f = c.mass f := by
  have cov : (⋃ i ∈ Finset.univ, (p.cell i).dom) = c.dom := by
    ext x
    simp only [mem_iUnion, Finset.mem_univ, exists_prop_of_true]
    exact ⟨fun ⟨i, hi⟩ => p.inside i hi, fun hx => (p.cover x hx).exists⟩
  have dis : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Disjoint fun i => (p.cell i).dom) := by
    intro i _ j _ hij
    exact disjoint_left.2 fun x hi hj => hij ((p.cover x (p.inside i hi)).unique hi hj)
  unfold Cell.mass
  rw [← integral_biUnion_finset Finset.univ (fun i _ => (p.cell i).meas) dis
    (fun i _ => hf.mono_set (p.inside i)), cov]

theorem sum_len (p : Tiles c ι) : ∑ i, (p.cell i).len = c.len := by
  simpa only [Cell.mass_const, mul_one] using p.sum_mass (fun _ => 1) (c.intg continuous_const)

def bind (p : Tiles c ι) (q : ∀ i, Tiles (p.cell i) κ) : Tiles c (ι × κ) where
  cell l := (q l.1).cell l.2
  inside l := Subset.trans ((q l.1).inside l.2) (p.inside l.1)
  cover x hx := by
    obtain ⟨i,hi,uni⟩ := p.cover x hx
    obtain ⟨j,hj,unj⟩ := (q i).cover x hi
    refine ⟨(i,j), hj, ?_⟩
    rintro ⟨u,v⟩ huv
    have hu : u = i := uni u ((q u).inside v huv)
    subst u
    exact Prod.ext rfl (unj v huv)

theorem ends (p : Tiles c ι) (i : ι) : c.a ≤ (p.cell i).a ∧ (p.cell i).b ≤ c.b := by
  have hb := p.inside i (show (p.cell i).b ∈ (p.cell i).dom from ⟨(p.cell i).lt, le_rfl⟩)
  refine ⟨?_, hb.2⟩
  by_contra! h
  exact (lt_irrefl c.a) (p.inside i (show c.a ∈ (p.cell i).dom from ⟨h,hb.1.le⟩)).1

theorem len_le (p : Tiles c ι) (i : ι) : (p.cell i).len ≤ c.len :=
  sub_le_sub (p.ends i).2 (p.ends i).1

end Tiles
end Impact
