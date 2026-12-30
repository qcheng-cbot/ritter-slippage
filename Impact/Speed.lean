import Impact.Modulus
import Impact.Quotient
/-! An explicit obstruction to approaching the threshold with a common
modulus of continuity after amplitude normalization. -/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Ritter

def ratio (v : ℝ → ℝ) := -triangle v / (Real.sqrt (A v)*Real.sqrt (B v))
def calibrated (v : ℝ → ℝ) (t : ℝ) := B v/A v * v t

variable {v : ℝ → ℝ} {h L : ℝ}

theorem flat_normal (hv : trip v) (hscale : A v = B v)
    (hh : 0 < h) (hw : h ≤ Strict.width) (hf : Strict.Flat v h) :
    h*Strict.gain * B v ≤ triangle v + threshold * (A v+B v) := by
  let x := v ∘ fun t => max 0 (min 1 t)
  have hx : Continuous x := hv.1.comp_continuous (by fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have he : EqOn x v (Icc 0 1) := by
    intro t ht
    dsimp only [x,Function.comp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have ha : Strict.energy x = A v := unit_eq fun _ ht => congrArg (· ^ 2) (he ht)
  have hb : Strict.size x = B v := unit_eq fun _ ht => congrArg abs (he ht)
  have hn : Strict.Normalized x :=
    ⟨⟨hx,(unit_eq he).trans hv.2⟩,ha.trans (hscale.trans hb.symm)⟩
  have hf' : Strict.Flat x h := by
    intro t ht u hu htu
    rw [he ht,he hu]
    exact hf _ ht _ hu htu
  have hz := hn.flat_gain hh hw hf'
  unfold Strict.value at hz
  rw [hb,impact_triangle hx he,expense_eq he] at hz
  exact hz

theorem flat_gap (hv : trip v) (hn : nonzero v) (hh : 0 < h) (hw : h ≤ 1/10^32)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, |u-t| ≤ h →
        |calibrated v u-calibrated v t| ≤ 1/10^24) :
    h/10^17 ≤ sSup quotients - ratio v := by
  obtain ⟨ha,hb⟩ := pos hv hn
  let a := Real.sqrt (A v)
  let b := Real.sqrt (B v)
  have pa : 0 < a := Real.sqrt_pos.2 ha
  have pb : 0 < b := Real.sqrt_pos.2 hb
  have ea : a^2 = A v := Real.sq_sqrt ha.le
  have eb : b^2 = B v := Real.sq_sqrt hb.le
  let k := b/a
  have hk := div_pos pb pa
  have he : dilate k v = calibrated v := by
    ext t
    rw [dilate,calibrated,←ea,←eb,div_pow]
  have hs : A (dilate k v) = B (dilate k v) := by
    rw [A_mul,B_mul,←ea,←eb]
    unfold k
    field_simp
  have hf' : Strict.Flat (dilate k v) h := by rw [he];exact hf
  have hh' := flat_normal (trip_mul hv k) hs hh hw hf'
  rw [triangle_mul hk.le,hs,B_mul,←eb] at hh'
  have hid : k^2*b^2 = k^3*(a*b) := by unfold k;field_simp
  rw [hid,Strict.gain] at hh'
  rw [xi,Series.exact_series.tsum_eq]
  change h/10^17 ≤ 2*threshold - -triangle v/(a*b)
  rw [le_sub_comm]
  apply (div_le_iff₀ (mul_pos pa pb)).2
  apply le_of_mul_le_mul_left _ (show 0 < k^3 from pow_pos hk _)
  linarith only [hh']

theorem oscillation (hv : trip v) (hn : nonzero v) (hh : 0 < h) (hw : h ≤ 1/10^32)
    (hg : sSup quotients - ratio v < h/10^17) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, |u-t| ≤ h ∧
      1/10^24 < |calibrated v u-calibrated v t| := by
  by_contra! hf
  exact hg.not_ge (flat_gap hv hn hh hw hf)

theorem speed_limit (hv : trip v) (hn : nonzero v) (hl : 1 ≤ L)
    (hlip : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      |calibrated v u-calibrated v t| ≤ L*|u-t|) :
    1/(10^49*L) ≤ sSup quotients - ratio v := by
  have hl' := zero_lt_one.trans_le hl
  have he : 1/(10^49*L) = (1/(10^32*L))/10^17 := by field_simp
  rw [he]
  have hw : 1/(10^32*L) ≤ 1/10^32 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine flat_gap hv hn (by positivity) hw ?_
  intro t ht u hu htu
  apply (hlip t ht u hu).trans
  refine (mul_le_mul_of_nonneg_left htu hl'.le).trans ?_
  field_simp
  norm_num

end Ritter
end Impact
