import Impact.Rate.Ends
import Impact.Finite.Model
/-! Subtracting a constant on the cell adds only an edge error. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def offset (d : ℝ) (x : ℝ → ℝ) (t : ℝ) := drive x t - d
def residue (d k : ℝ) (x : ℝ → ℝ) (t : ℝ) := offset d x t - k*x t
def penalty (d : ℝ) := 800000 + 3000*|d|

variable {v f g u : ℝ → ℝ} {c d k h : ℝ} {I : Cell}

theorem penalty_pos (d : ℝ) : 0 < penalty d := by unfold penalty;positivity

theorem cut_linear {w : ℝ → ℝ} (he : ∀ t, w t = g t - k*f t) (I : Cell) (t : ℝ) :
    clipTo I w t = clipTo I g t - k*clipTo I f t := by
  unfold clipTo indicator
  split
  · exact he _
  simp

theorem form_minus (hf : Nice f) (hg : Nice g) (hu : Nice u) :
    form unit unit f (fun t => g t-u t) =
      form unit unit f g-form unit unit f u := by
  unfold form
  rw [←integral_sub (hf.form_ig hg) (hf.form_ig hu)]
  simp only [integrand,mul_sub]

theorem cut_hold (hv : Relax.Field 512 v) :
    Held (clipTo unit v) ∧ Relax.Field 512 (clipTo unit v) :=
  ⟨⟨⟨_,bounded_clip hv unit⟩,fun _ ht => indicator_of_notMem ht _⟩,bounded_clip hv unit⟩

theorem hold_eq (v : ℝ → ℝ) : clipTo unit v =ᵐ[μ] v :=
  (ae_restrict_mem unit.meas).mono fun _ ht => indicator_of_mem ht _

theorem two_cuts_field (hm : Relax.Field 512 v) (hb : unit.mass v=0) (hi : Interior I h) :
    form unit unit (diff (clipTo I v) h) (diff (clipTo I (drive v)) h) ≤
      4*excess v + 800000*h := by
  obtain ⟨ha,ha'⟩ := cut_hold hm
  have he := hold_eq v
  have hb' : unit.mass (clipTo unit v) = 0 := (integral_congr_ae he).trans hb
  have hx : excess (clipTo unit v) = excess v := by
    unfold excess
    rw [FiniteRate.impact_eq he,expense,expense]
    change impact v + threshold * (Strict.energy _ + Strict.size _) = impact v + threshold *
      (Strict.energy _ + Strict.size _)
    rw [FiniteRate.energy_eq he,FiniteRate.size_eq he]
  have hl : clipTo I (clipTo unit v) = clipTo I v := by
    ext t;unfold clipTo
    by_cases ht : t ∈ I.dom
    · rw [indicator_of_mem ht,indicator_of_mem (hi.inside ht),indicator_of_mem ht]
    rw [indicator_of_notMem ht,indicator_of_notMem ht]
  have hr : clipTo I (drive (clipTo unit v)) = clipTo I (drive v) := by
    ext t;unfold clipTo drive
    by_cases ht : t ∈ I.dom
    · rw [indicator_of_mem ht,indicator_of_mem (hi.inside ht),indicator_of_mem ht]
    rw [indicator_of_notMem ht,indicator_of_notMem ht]
  simpa only [hl,hr,hx] using two_cuts ha ha' hb' hi

theorem edge_cost (hm : Relax.Field 512 v) (hb : unit.mass v=0) (hi : Interior I h) (d : ℝ) :
    form unit unit (diff (clipTo I v) h) (diff (clipTo I (offset d v)) h) ≤
      4*excess v + penalty d*h := by
  have he : diff (clipTo I (offset d v)) h = fun t =>
      diff (clipTo I (drive v)) h t - diff (clipTo I (fun _ => d)) h t := by
    have h0 := cut_linear (f:=fun _ => d) (g:=drive v) (w:=offset d v) (k:=1)
      (fun _ => by rw [offset,one_mul]) I
    ext t
    unfold diff
    rw [h0,h0]
    ring
  have hv := diff_clip hm I h
  have hg := (hi.translated (show Nice (drive v) from ⟨_,root_bound hm⟩)).nice
  have hu := (hi.translated (Nice.const d)).nice
  have hc := (column_le hv hu).trans (mul_le_mul_of_nonneg_left (edge_mass hi d) (by norm_num))
  rw [he,form_minus ⟨_,hv⟩ hg hu]
  unfold penalty
  linarith only [two_cuts_field hm hb hi,(abs_le.mp hc).1,
    mul_nonneg (abs_nonneg d) hi.pos.le]

end Impact.Rate

