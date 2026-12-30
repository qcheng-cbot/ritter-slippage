import Impact.Moving.Potential
/-! Nested intervals and a cutoff which is one in their inner quarter. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax

def win (c r : ℝ) := Ioo (c-r) (c+r)
def lip (r : ℝ) := 4/r
def cut (c r t : ℝ) := max (1-max (lip r*|t-c|-1) 0) 0
def localize (b : ℝ → ℝ) (c r t : ℝ) := cut c r t * b t
def changes (b : ℝ → ℝ) (c r h : ℝ) := (win c r).indicator (fun t => |diff b h t|)

structure Flag (b : ℝ → ℝ) : Prop extends Held b where
  bit : ∀ t, b t = 0 ∨ b t = 1

variable {b : ℝ → ℝ} {c r d t u h : ℝ}

theorem win_iff : t ∈ win c r ↔ |t-c| < r := by
  rw [abs_lt];unfold win;rw [mem_Ioo];constructor <;> rintro ⟨a,b⟩ <;>
    constructor <;> linarith

theorem win_mono (h : r ≤ d) : win c r ⊆ win c d :=
  fun _ ht => win_iff.mpr ((win_iff.mp ht).trans_le h)

theorem lip_pos (hr : 0 < r) : 0 < lip r := by unfold lip;positivity

theorem cut_nn (c r t : ℝ) : 0 ≤ cut c r t := le_max_right _ _

theorem cut_le (c r t : ℝ) : cut c r t ≤ 1 :=
  max_le (sub_le_self _ (le_max_right _ _)) zero_le_one

theorem cut_lip (hr : 0 < r) (c t u : ℝ) :
    |cut c r u - cut c r t| ≤ lip r * |u-t| := by
  unfold cut
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right,←mul_sub,abs_mul,abs_of_pos (lip_pos hr)]
  apply mul_le_mul_of_nonneg_left _ (lip_pos hr).le
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

theorem cut_off (hr : 0 < r) (ht : t ∉ win c (r/2)) : cut c r t = 0 := by
  have hu := le_of_not_gt (mt win_iff.mpr ht)
  have he : 2 ≤ lip r * |t-c| := by
    rw [lip,div_mul_eq_mul_div,le_div_iff₀ hr];linarith only [hu]
  exact max_eq_right (by linarith only [he,le_max_left (lip r * |t-c|-1) 0])

theorem cut_in (hr : 0 < r) (ht : t ∈ win c (r/4)) : cut c r t = 1 := by
  have he : lip r * |t-c| ≤ 1 := by
    rw [lip,div_mul_eq_mul_div,div_le_iff₀ hr];linarith only [win_iff.mp ht]
  rw [cut,max_eq_right (sub_nonpos.mpr he),sub_zero,max_eq_left zero_le_one]

theorem cut_center (hr : 0 < r) (ht : t ∈ win c (r/8)) (hh : 0 ≤ h) (h1 : h ≤ r/8) :
    cut c r t = 1 ∧ cut c r (t+h) = 1 := by
  apply And.intro
  · exact cut_in hr (win_mono (by linarith) ht)
  apply cut_in hr
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem cut_shift (hr : 0 < r) (ht : t ∉ win c r) (hh : 0 ≤ h) (h1 : h ≤ r/8) :
    cut c r t = 0 ∧ cut c r (t+h) = 0 := by
  exact ⟨cut_off hr (fun ht' => ht (win_mono (by linarith) ht')),
    cut_off hr (fun ht' => ht ⟨by linarith [ht'.1],by linarith [ht'.2]⟩)⟩

theorem cut_nice (c r : ℝ) : Nice (cut c r) :=
  ⟨1,(show Continuous (cut c r) by unfold cut;fun_prop).measurable,fun t =>
    (abs_of_nonneg (cut_nn _ _ _)).trans_le (cut_le _ _ _)⟩

theorem Flag.abs_le (hb : Flag b) (t : ℝ) : |b t| ≤ 1 := by
  rcases hb.bit t with h|h <;> rw [h] <;> norm_num

theorem Flag.delta (hb : Flag b) (t h : ℝ) :
    |diff b h t| ≤ 1 ∧ |diff b h t| = (diff b h t)^2 := by
  unfold diff
  rcases hb.bit t with h1|h1 <;> rcases hb.bit (t+h) with h2|h2 <;> rw [h1,h2] <;> norm_num

theorem changes_nn (b : ℝ → ℝ) (c r h t : ℝ) : 0 ≤ changes b c r h t :=
  indicator_nonneg (fun _ _ => abs_nonneg _) _

theorem Flag.cost (hb : Flag b) (c r h : ℝ) : Nice (changes b c r h) := by
  have hi : Nice (diff b h) := (nice_shift hb.nice h).sub hb.nice
  exact Nice.ind ⟨1,continuous_abs.measurable.comp hi.meas,fun t => by
    rw [Function.comp_apply,abs_abs];exact (hb.delta _ _).1⟩ measurableSet_Ioo

theorem Flag.local (hb : Flag b) (c r : ℝ) : Held (localize b c r) :=
  ⟨(cut_nice c r).mul hb.nice,fun t ht => by rw [localize,hb.off t ht,mul_zero]⟩

theorem Flag.step (hb : Flag b) (hr : 0 < r) (hc : win c r ⊆ unit.dom)
    (hh : 0 ≤ h) (h1 : h ≤ r/8) :
    Held (diff (localize b c r) h) := by
  have hg := (hb.local c r).nice
  refine ⟨(nice_shift hg h).sub hg,fun t ht => ?_⟩
  obtain ⟨hu,hv⟩ := cut_shift hr (mt (@hc t) ht) hh h1
  simp only [diff,localize,hu,hv,zero_mul,sub_zero]

end Impact.Moving
