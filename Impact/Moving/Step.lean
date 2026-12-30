import Impact.Moving.Window
/-! A localized first variation against translations. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Moving
open Choice Relax


def Test (b : ℝ → ℝ) (c r C : ℝ) : Prop :=
  ∀ h, 0 < h → h ≤ r/8 → ∀ᵐ t ∂μ, cut c r t ≠ 0 →
    diff b h t * diff (even (localize b c r)) h t ≤ C*h*|diff b h t|

def count (b : ℝ → ℝ) (c r h : ℝ) := unit.mass (changes b c r h)

variable {b : ℝ → ℝ} {c r h t C : ℝ}

theorem Flag.split (hb : Flag b) (hr : 0 < r) (hh : 0 ≤ h) (c t : ℝ) :
    |diff (localize b c r) h t - cut c r t * diff b h t| ≤ lip r*h := by
  have he : diff (localize b c r) h t - cut c r t * diff b h t =
      (cut c r (t+h)-cut c r t)*b (t+h) := by unfold diff localize;ring
  rw [he,abs_mul]
  have hu := cut_lip hr c t (t+h)
  rw [add_sub_cancel_left,abs_of_nonneg hh] at hu
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb.abs_le _)).trans hu

theorem outside (hr : 0 < r) (ht : cut c r t ≠ 0) : t ∈ win c r :=
  win_mono (by linarith : r/2 ≤ r) (by_contra fun hn => ht (cut_off hr hn))

theorem Flag.small (hb : Flag b) (hr : 0 < r) (hh : 0 ≤ h) (c t : ℝ) :
    |diff (localize b c r) h t| ≤ changes b c r h t + lip r*h := by
  have hu : |cut c r t * diff b h t| ≤ changes b c r h t := by
    by_cases ht : cut c r t = 0
    · rw [ht,zero_mul,abs_zero];apply changes_nn
    rw [changes,indicator_of_mem (outside hr ht),abs_mul,abs_of_nonneg (cut_nn _ _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _ _)
  have hv := hb.split hr hh c t
  rw [_root_.abs_le] at hu hv ⊢
  constructor <;> linarith

theorem Flag.step_bound (hb : Flag b) (hr : 0 < r) (hh : 0 < h) (hc : 0 ≤ C)
    {y : ℝ} (ht : cut c r t ≠ 0 → diff b h t*y ≤ C*h*|diff b h t|) :
    diff (localize b c r) h t*y ≤ C*h*changes b c r h t + lip r*h*|y| := by
  have hu : (cut c r t * diff b h t)*y ≤ C*h*changes b c r h t := by
    by_cases hz : cut c r t = 0
    · rw [hz,zero_mul,zero_mul];exact mul_nonneg (by positivity) (changes_nn _ _ _ _ _)
    rw [changes,indicator_of_mem (outside hr hz),mul_assoc (cut _ _ _)]
    exact (mul_le_mul_of_nonneg_left (ht hz) (cut_nn _ _ _)).trans
      (mul_le_of_le_one_left (by positivity) (cut_le _ _ _))
  have hv := mul_le_mul_of_nonneg_right (hb.split hr hh.le c t) (abs_nonneg y)
  rw [←abs_mul] at hv
  linarith only [hu,(le_abs_self _).trans hv]

theorem Flag.step_int (hb : Flag b) (hr : 0 < r) (hc : win c r ⊆ unit.dom)
    (hh : 0 < h) (h1 : h ≤ r/8) :
    unit.mass (fun t => |diff (localize b c r) h t|) ≤ count b c r h + lip r*h := by
  rw [count,←one_mul (lip r*h),←unit_len,←Cell.mass_const,
    ←(hb.cost c r h).mass_add (Nice.const _)]
  exact integral_mono (hb.step hr hc hh.le h1).nice.ig.abs
    ((hb.cost c r h).add (Nice.const _)).ig (hb.small hr hh.le c)

theorem Flag.local_energy (hb : Flag b) (hr : 0 < r) (hc : win c r ⊆ unit.dom)
    (hp : 0 ≤ C) (hT : Test b c r C) (hh : 0 < h) (h1 : h ≤ r/8) :
    energy (diff (localize b c r) h) ≤ C*h*count b c r h +
      lip r*h*(8/3*(count b c r h + lip r*h)) := by
  let g := localize b c r
  have hd := hb.step hr hc hh.le h1
  obtain ⟨hi,he⟩ := energy_eq hd.nice
  obtain ⟨hj,hl⟩ := even_L1 hd.nice
  have hm := (hb.local c r).commute_even hd
  have hu := hb.cost c r h
  rw [he]
  trans ∫ t, C*h*changes b c r h t + lip r*h*|even (diff g h) t| ∂μ
  · apply integral_mono_ae hi (((hu.ig).const_mul _).add (hj.abs.const_mul _))
    filter_upwards [hT h hh h1] with t ht
    rw [Pi.add_apply,hm]
    exact hb.step_bound hr hh hp ht
  rw [integral_add (hu.ig.const_mul _) (hj.abs.const_mul _),integral_const_mul,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left (hb.step_int hr hc hh h1) (by norm_num)))
    (mul_nonneg (lip_pos hr).le hh.le))

end Impact.Moving
