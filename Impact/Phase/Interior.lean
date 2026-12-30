import Impact.Phase.Essential
/-! On the entire open trading horizon both mean rates agree almost
everywhere with continuous functions. Their primitives are C¹. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {f g : ℝ → ℝ} {m : ℝ → Mix} {M c L y r h ε : ℝ}

theorem Close.average (hf : Nice f) (hh : 0 < h) (hu : h ≤ r)
    (he : ∀ᵐ t : ℝ, t ∈ win c r → |f t-y| ≤ ε) :
    |middle f h c-y| ≤ ε := by
  let a := c-h/2
  let I : Cell := ⟨a,a+h,lt_add_of_pos_right a hh⟩
  have hi : I.dom ⊆ win c r := by
    intro u hv
    change c-h/2 < u ∧ u ≤ c-h/2+h at hv
    constructor <;> linarith only [hv.1,hv.2,hh,hu]
  have hl : I.len = h := by simp [Cell.len,I]
  have hk : IntegrableOn f I.dom := (hf.ii a (a+h)).1
  have hp := I.intg (continuous_const (y:=y))
  have hm : I.mass (fun t => f t-y) = box f h a-h*y := by
    have heq : I.mass (fun _ => y) = h*y := by rw [I.mass_const,hl]
    rw [←heq];exact integral_sub hk hp
  rw [middle,Moving.avg,show c-h/2=a by rfl,div_sub' hh.ne',abs_div,abs_of_pos hh,
    div_le_iff₀ hh,←hm]
  apply abs_integral_le_integral_abs.trans
  trans I.mass (fun _ => ε)
  · apply integral_mono_ae (hk.sub hp).abs (I.intg continuous_const)
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem I.meas] with t ht ht'
    exact ht (hi ht')
  rw [I.mass_const,hl,mul_comm]

theorem Close.identify (he : Close f c y) (hf : Nice f) (hx : point f c) : f c = y := by
  by_contra hn
  have ha := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨r,hr,hs⟩ := he _ ha
  have hi : |f c-y| ≤ |f c-y|/2 := by
    apply le_of_tendsto ((hx.sub_const y).abs)
    filter_upwards [self_mem_nhdsWithin,(eventually_le_nhds hr).filter_mono nhdsWithin_le_nhds]
      with h hh hu
    exact Close.average hf hh hu hs
  linarith only [hi,ha]

theorem actual (hf : Nice f) (he : ∀ t ∈ Ioo (0:ℝ) 1, Close f t (g t)) :
    f =ᵐ[μ] g := by
  have ht : Held (unit.dom.indicator f) :=
    ⟨hf.ind unit.meas,fun _ h => indicator_of_notMem h _⟩
  have hu : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem unit.meas,ae_restrict_of_ae hu,
    ae_restrict_of_ae (points ht.ig)] with t ht1 ht2 ht3
  have h : t ∈ Ioo (0:ℝ) 1 := ⟨ht1.1,lt_of_le_of_ne ht1.2 ht2⟩
  have hi : Close (unit.dom.indicator f) t (g t) := by
    intro ε hε
    obtain ⟨r,hr,hp⟩ := he t h ε hε
    obtain ⟨d,hd,hq⟩ := near ((window hr t).and (isOpen_Ioo.eventually_mem h))
    refine ⟨d,hd,?_⟩
    filter_upwards [hp] with u hv hw
    obtain ⟨h1,h2⟩ := hq u hw
    rw [indicator_of_mem (show u ∈ unit.dom from ⟨h2.1,h2.2.le⟩)]
    exact hv h1
  have hy := hi.identify ht.nice ht3
  rwa [indicator_of_mem ht1] at hy

def Interior (f g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Ioo 0 1) ∧ f =ᵐ[μ] g ∧
    ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (stock f) (g t) t

theorem continuous_version (hf : Nice f) (he : ∀ t ∈ Ioo (0:ℝ) 1, ∃ y, Close f t y) :
    Interior f (deriv (stock f)) := by
  have h (t) (ht : t ∈ Ioo (0:ℝ) 1) : Close f t (deriv (stock f) t) := by
    obtain ⟨y,hy⟩ := he t ht
    rw [(hy.derivative hf).deriv];exact hy
  exact ⟨continuous_close h,actual hf h,fun _ ht => (h _ ht).derivative hf⟩

theorem smooth (hm : Schedule M m) (hz : I m + threshold*(A m+B m) = 0) :
    Interior (X m) (deriv (stock (X m))) ∧ Interior (Z m) (deriv (stock (Z m))) := by
  obtain ⟨L,hL⟩ := support hm hz
  constructor
  · apply continuous_version ⟨_,hm.x⟩
    intro t ht
    obtain ⟨x,_,hx,_⟩ := close hm hL ht
    exact ⟨x,hx⟩
  apply continuous_version ⟨_,hm.z⟩
  intro t ht
  obtain ⟨_,z,_,hz⟩ := close hm hL ht
  exact ⟨z,hz⟩

end Impact.Phase

