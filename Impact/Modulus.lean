import Impact.Normalization
import Impact.Witness
/-!
A uniform scale obstruction. The constants have been kept deliberately
conservative. Only the linear dependence on the length of a flat window
is of interest.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict

def width : ℝ := 1/10^32
def height : ℝ := 1/10^24
def gain : ℝ := 1/10^17
def amp : ℝ := 1/10^10

def Flat (v : ℝ → ℝ) (h : ℝ) := ∀ t ∈ unit.closed, ∀ u ∈ unit.closed,
  |u-t| ≤ h → |v u - v t| ≤ height

variable {v : ℝ → ℝ} {h : ℝ}

theorem Flat.neg (hf : Flat v h) : Flat (-v) h := by
  intro t ht u hu htu
  rw [Pi.neg_apply,Pi.neg_apply, show -v u - -v t = -(v u-v t) by ring,abs_neg]
  exact hf _ ht _ hu htu

theorem Normalized.modulus (hv : Normalized v)
    {t u : ℝ} (ht : 0 ≤ t) (hu : u ≤ 1) (hle : t ≤ u) (hδ : u-t ≤ width) :
    |future v t - future v u| ≤ floorS/100 := by
  have hw : F2 width = 2*(1/10^16) := by
    rw [F2, (Real.sqrt_eq_iff_eq_sq (by norm_num [width] : 0 ≤ width)
      (by norm_num : (0:ℝ) ≤ 1/10^16)).mpr (by norm_num [width])]
  have hh := future_sq hv.round.1 ht hle hu
  have ha := mul_le_mul_of_nonneg_left (F2_mono hδ) (show (0:ℝ) ≤ 2 by norm_num)
  rw [hw] at ha
  apply le_of_sq_le_sq _ (by norm_num [floorS])
  rw [sq_abs]
  refine hh.trans ((mul_le_mul ha (hv.scale.le.trans hv.le_one) (energy_nn v)
    (by norm_num)).trans ?_)
  norm_num [floorS]

theorem past_change (hv : Normalized v) {x : ℝ → ℝ} (hx : Continuous x)
    (hb : ∀ t, |x t| ≤ 5*amp^2) {u : ℝ} (hu : u ∈ unit.dom) :
    |past (fun t => root ((v+x) t)) u| ≤ 4 := by
  have he : size (v+x) ≤ size v + 5*amp^2 := by
    have hle := unit.mass_mono (hv.round.1.add hx).abs (hv.round.1.abs.add
      (continuous_const (y:=5*amp^2))) fun t _ =>
        (abs_add_le _ _).trans (add_le_add le_rfl (hb t))
    rw [unit.mass_add hv.round.1.abs continuous_const,unit.mass_const,unit_len,one_mul] at hle
    exact hle
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  refine (past_sq (hv.round.1.add hx) hu).trans ?_
  change 2 * size (v+x) ≤ 4^2
  unfold amp at he
  linarith only [hv.le_one,he]

theorem lower_gain {t : ℝ} (hv : Normalized v) (hm : floorS ≤ -future v t)
    (c : Cell) (hc : c.dom ⊆ unit.dom)
    (hnear : ∀ u ∈ c.dom, |v u| ≤ height ∧ |future v u + (-future v t)| ≤ floorS/100) :
    c.len*gain ≤ value v threshold := by
  let m := -future v t
  have hm' : 0 < m := lt_of_lt_of_le (by norm_num [floorS]) hm
  have he : 0 < amp := by norm_num [amp]
  have he' : amp ≤ 1 := by norm_num [amp]
  have hsmall : (5*4 + 42*threshold)*amp ≤ m/100 := by
    change floorS ≤ m at hm
    unfold amp
    unfold floorS at hm
    linarith only [hm,threshold_basic]
  obtain ⟨x,hx,hx0,hxm,hxb,hxs⟩ := spike c he
  have hz : Round (v+x) :=
    ⟨hv.round.1.add hx,(unit.mass_add hv.round.1 hx).trans (by
      rw [localize c hc x hx0, hxm, hv.round.2,add_zero])⟩
  have hi := change hv.round.1 hx threshold
  have h0 : ∀ u ∉ c.dom, changeAt v x threshold u = 0 := fun u hu => change_zero _ (hx0 u hu)
  have hg : Continuous (fun u => m*amp/10 - m*root (x u)) := by fun_prop
  have hle : c.mass (changeAt v x threshold) ≤
      c.mass (fun u => m*amp/10 - m*root (x u)) := by
    apply setIntegral_mono_on (hi.1.mono_set hc) (c.intg hg) c.meas
    intro u hu
    obtain ⟨h1,h2⟩ := hnear _ hu
    rw [show height = (amp/100)^2 by norm_num [height,amp]] at h1
    exact pointwise hm' he he' threshold_nn h1 (hxb u) (past_change hv hx hxb (hc hu))
      (h2.trans (div_le_div_of_nonneg_right hm (by norm_num))) hsmall
  rw [c.mass_sub (g:=fun t => m * root (x t)) continuous_const (continuous_const.mul (root_cont.comp hx)),
    c.mass_const,c.mass_mul] at hle
  have heq := hi.2
  rw [localize c hc _ h0] at heq
  have hm1 : gain ≤ m*amp/10 := by
    change floorS ≤ m at hm
    unfold floorS at hm
    unfold gain amp
    linarith only [hm]
  have hh : 0 ≤ value (v+x) threshold := threshold_safe.2 _ hz
  linarith only [hh,heq,hle,mul_le_mul_of_nonneg_left hxs hm'.le,mul_le_mul_of_nonneg_left hm1 c.pos.le]

theorem future_last (v : ℝ → ℝ) : future v 1 = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  dsimp only
  rw [G_zero (sub_nonpos.mpr (show t ≤ 1 from ht.2)),zero_mul]

theorem peak_gain (hv : Normalized v) (hh : 0 < h) (hw : h ≤ width)
    (hf : Flat v h) (hs : ∃ t ∈ unit.closed, floorS < stock v t) :
    h*gain ≤ value v threshold := by
  obtain ⟨x,hx,hx'⟩ := hs
  obtain ⟨t,ht,hm⟩ := (isCompact_Icc : IsCompact unit.closed).exists_isMaxOn
    ⟨x,hx⟩ (stock_cont hv.round.1).continuousOn
  have hp := hx'.trans_le (hm hx)
  have hpos : 0 < stock v t := (show 0 < floorS by norm_num [floorS]).trans hp
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne ht.1 fun he => by
        change 0 = t at he
        rw [← he,stock,intervalIntegral.integral_same] at hpos
        exact hpos.false
    · exact lt_of_le_of_ne ht.2 fun he => by
        change t = 1 at he
        rw [he,stock_end hv.round] at hpos
        exact hpos.false
  have hz := (hm.isLocalMax (Icc_mem_nhds ht'.1 ht'.2)).hasDerivAt_eq_zero (stock_deriv hv.round.1 _)
  have hm' : floorS ≤ -future v t := by
    linarith only [hp,at_max_bound hv.round ht' hm hpos]
  have hne : t+h ≤ 1 := by
    by_contra! hno
    have hl := hv.modulus ht'.1.le le_rfl ht'.2.le (show 1-t ≤ width by linarith only [hno,hw])
    rw [future_last,sub_zero,abs_le] at hl
    unfold floorS at *
    linarith only [hm',hl.1]
  let c : Cell := ⟨t,t+h,by linarith⟩
  have hc : c.dom ⊆ unit.dom := Ioc_subset_Ioc ht'.1.le hne
  rw [show h = c.len by change h = t+h-t;ring]
  refine lower_gain hv hm' c hc ?_
  intro u hu
  have htu : t < u := hu.1
  have hh' : u-t ≤ h := by linarith only [show u ≤ t+h from hu.2]
  have hf' := hf t ht u (unit.sub (hc hu)) (by rw [abs_of_pos (sub_pos.mpr htu)];exact hh')
  rw [hz,sub_zero] at hf'
  refine ⟨hf',?_⟩
  rw [←sub_eq_add_neg,abs_sub_comm]
  exact hv.modulus ht'.1.le (hc hu).2 htu.le (hh'.trans hw)

theorem Normalized.flat_gain (hv : Normalized v) (hh : 0 < h) (hw : h ≤ width)
    (hf : Flat v h) : h*gain * size v ≤ value v threshold := by
  by_cases hs : size v / 25 < -impact v
  · have hle : h*gain * size v ≤ h*gain :=
      mul_le_of_le_one_right (mul_nonneg hh.le (by norm_num [gain])) hv.le_one
    refine hle.trans ?_
    obtain ⟨t,ht,hx⟩ := hv.big hs
    rcases le_total 0 (stock v t) with h0|h0
    · rw [abs_of_nonneg h0] at hx
      exact peak_gain hv hh hw hf ⟨t,ht,hx⟩
    · rw [abs_of_nonpos h0] at hx
      rw [←neg_value]
      apply peak_gain hv.neg hh hw hf.neg
      refine ⟨t,ht,?_⟩
      simp only [stock,Pi.neg_apply,intervalIntegral.integral_neg]
      exact hx
  · have hc : h*gain ≤ 2*threshold-1/25 := by
      unfold width at hw
      unfold gain
      linarith only [hw,Witness.lower]
    change h*gain*size v ≤ impact v+threshold*(energy v+size v)
    rw [hv.scale]
    linarith only [le_of_not_gt hs,mul_le_mul_of_nonneg_right hc (size_nn v)]

end Strict
end Impact
