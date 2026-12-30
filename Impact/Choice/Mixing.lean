import Impact.Choice.Peak
import Impact.Relax.Maximum
/-! Every bounded optimal mixture with nonzero volume uses both directions
on a set of positive measure in every neighborhood of each nonzero global
inventory extremum. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

open Strict Moving

variable {x z : ℝ → ℝ} {m : ℝ → Mix} {M c r : ℝ}

theorem form_zero (hx : Nice x) (hz : Nice z)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, stock x t = 0) : form unit unit x z = 0 := by
  have hf (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) : future x c = 0 := by
    have hi := layer_ig hx c
    have he : future x c = ∫ p, layer x c p ∂(μ.prod posReal) := by
      rw [integral_prod _ hi]
      simp only [layer_row];rfl
    rw [he,integral_prod_symm _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨h1,h2⟩ := edge_mem hc (show 0 < y from hy)
    rw [layer_col hx hc hy,hs _ ⟨hc.1.trans h1,h2⟩,hs _ hc,sub_zero];rfl
  rw [form,integral_prod_symm _ (hx.form_ig hz)]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem unit.meas] with t ht
  change (∫ u in unit.dom, G (u-t)*(x u*z t)) = 0
  simp only [←mul_assoc,integral_mul_const]
  exact mul_eq_zero.mpr (Or.inl (hf t (unit.sub ht)))

theorem turn_exists (hm : Schedule M m) (hb : 0 < B m)
    (hz : I m + threshold*(A m+B m) = 0) : ∃ c, Turn (X m) c := by
  have hx : Nice (X m) := ⟨_,hm.x⟩
  have hn : ∃ t ∈ Icc (0:ℝ) 1, stock (X m) t ≠ 0 := by
    by_contra! hs
    have he : I m = 0 := form_zero hx ⟨_,hm.z⟩ hs
    have hp := Ritter.strict_pos
    have ha : 0 ≤ A m := unit.mass_nn (fun t _ => (m t).an)
    linarith only [he,hz,mul_pos hp (add_pos_of_nonneg_of_pos ha hb)]
  obtain ⟨t,ht,hn⟩ := hn
  rcases hn.lt_or_gt with hp|hp
  · have hv : 0 < stock (-(X m)) t := by rw [stock_neg];linarith
    obtain ⟨u,hu,h⟩ := some_peak hx.neg (mass_neg _ hm.balanced) ht hv
    exact ⟨u,hu,Or.inr h⟩
  obtain ⟨u,hu,h⟩ := some_peak hx hm.balanced ht hp
  exact ⟨u,hu,Or.inl h⟩

def mixedSet (m : ℝ → Mix) (c r : ℝ) : Set ℝ :=
  {t | t ∈ win c r ∧ 0 < (m t).buy.p ∧ 0 < (m t).sell.p}

theorem mixing (hm : Schedule M m) (hz : I m + threshold*(A m+B m) = 0)
    (hc : Turn (X m) c) (hr : 0 < r) : 0 < μ (mixedSet m c r) := by
  by_contra! he
  have hp : ∀ᵐ t ∂μ, t ∈ win c r → Pure (m t) := by
    apply ae_iff.mpr
    apply measure_mono_null _ (nonpos_iff_eq_zero.mp he)
    intro t ht
    simp only [mem_setOf_eq,Pure,not_forall,Classical.not_not] at ht
    exact ⟨ht.choose,ht.choose_spec⟩
  obtain ⟨hq,hw⟩ := hc.critical ⟨_,hm.x⟩ hm.balanced
  exact hw (one_way hm hz hc.1 hq hr hp)

theorem strict_pure (hm : Schedule M m) (hb : 0 < B m)
    (hp : ∀ᵐ t ∂μ, Pure (m t)) : 0 < I m + threshold*(A m+B m) := by
  apply hm.safe.lt_of_ne
  intro h
  obtain ⟨c,hc⟩ := turn_exists hm hb h.symm
  obtain ⟨hq,hw⟩ := hc.critical ⟨_,hm.x⟩ hm.balanced
  exact hw (one_way hm h.symm hc.1 hq zero_lt_one (hp.mono fun _ ht _ => ht))

theorem necessary :
    (∃ m, Schedule (Real.sqrt 512) m ∧ 1/4000 ≤ B m ∧ A m = B m ∧
      I m + threshold*(A m+B m) = 0) ∧
    (∀ {M : ℝ} {m : ℝ → Mix}, Schedule M m → 0 < B m →
      I m + threshold*(A m+B m) = 0 →
      (∃ c, Turn (X m) c) ∧
      ∀ c, Turn (X m) c → ∀ r : ℝ, 0 < r → 0 < μ (mixedSet m c r)) :=
  ⟨attained,fun hm hb hz => ⟨turn_exists hm hb hz,fun _ hc _ hr => mixing hm hz hc hr⟩⟩

end Impact.Choice
