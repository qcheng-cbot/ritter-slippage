import Impact.Descent
import Impact.Gap.Graph
/-!
L² estimates for the forward and backward fields. These bounds do not
require a pointwise bound on the trading rate.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict

def energy (v : ℝ → ℝ) := unit.mass fun t => v t ^ 2
def size (v : ℝ → ℝ) := unit.mass fun t => |v t|
theorem energy_nn (v : ℝ → ℝ) : 0 ≤ energy v := unit.mass_nn fun _ _ => sq_nonneg _
theorem size_nn (v : ℝ → ℝ) : 0 ≤ size v := unit.mass_nn fun _ _ => abs_nonneg _

theorem cauchy {f g v : ℝ → ℝ} (hf : IntegrableOn f unit.dom)
    (hg : IntegrableOn g unit.dom) (hv : Continuous v) (hs : ∀ t ∈ unit.dom, (f t)^2 ≤ g t) :
    (unit.mass (fun t => f t * v t))^2 ≤ unit.mass g * energy v := by
  apply Gap.quadratic (energy_nn v) (unit.mass_nn fun t ht => (sq_nonneg _).trans (hs t ht))
  intro a
  unfold energy
  have hi := mul_on unit hf hv
  have hi2 := unit.intg (hv.pow 2)
  rw [← Cell.mass_mul,← Cell.mass_mul]
  unfold Cell.mass
  rw [←integral_sub (hi.const_mul _) (hi2.const_mul _)]
  apply setIntegral_mono_on ((hi.const_mul _).sub (hi2.const_mul _)) hg unit.meas
  intro t ht
  dsimp only [Pi.sub_apply]
  linarith only [sq_nonneg (a*v t-f t),hs t ht]

def G2 (x : ℝ) := (G x)^2
def F2 (x : ℝ) := 2 * Real.sqrt x

theorem G2_eq : G2 = posPow (-1/2) := by
  ext x
  unfold G2 G posPow
  rw [← Real.rpow_mul_natCast (le_max_right _ _)]
  norm_num

theorem F2_mono : Monotone F2 :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)

theorem F2_zero {x : ℝ} (hx : x ≤ 0) : F2 x = 0 := by
  rw [F2,Real.sqrt_eq_zero_of_nonpos hx,mul_zero]

theorem G2_ii (a b : ℝ) : IntervalIntegrable G2 volume a b := by
  rw [G2_eq]
  exact posPow_ii (by norm_num) (by norm_num) _ _

theorem G2_int (a b : ℝ) : (∫ t in a..b, G2 t) = F2 b-F2 a := by
  have he (x : ℝ) : posPow (1/2) x = Real.sqrt x := by
    rcases le_total 0 x with h|h
    · rw [posPow_of_nonneg _ h,Real.sqrt_eq_rpow]
    · rw [posPow_of_nonpos (by norm_num) h,Real.sqrt_eq_zero_of_nonpos h]
  unfold F2
  rw [G2_eq,posPow_int (by norm_num) (by norm_num),show (-1/2:ℝ)+1 = 1/2 by norm_num,he,he]
  ring

theorem G2_intL (t : ℝ) : IntegrableOn (fun u => G2 (t-u)) unit.dom := by
  have h := (G2_ii (t-unit.a) (t-unit.b)).comp_sub_left t
  rw [sub_sub_cancel,sub_sub_cancel] at h
  exact h.1

theorem G2_intR (u : ℝ) : IntegrableOn (fun t => G2 (t-u)) unit.dom := by
  have h := (G2_ii (unit.a-u) (unit.b-u)).comp_sub_right u
  rw [sub_add_cancel,sub_add_cancel] at h
  exact h.1

theorem row2 (t : ℝ) : unit.mass (fun u => G2 (t-u)) = F2 t - F2 (t-1) := by
  rw [Cell.mass_eq,intervalIntegral.integral_comp_sub_left,G2_int,
    show unit.a = 0 from rfl,sub_zero]
  rfl

theorem col2 (u : ℝ) : unit.mass (fun t => G2 (t-u)) = F2 (1-u) - F2 (0-u) := by
  rw [Cell.mass_eq,intervalIntegral.integral_comp_sub_right,G2_int]
  rfl

theorem past_sq {v : ℝ → ℝ} (hv : Continuous v) {t : ℝ} (ht : t ∈ unit.dom) :
    (past (fun s => root (v s)) t)^2 ≤ 2 * size v := by
  have h := cauchy (G_intL unit t) (G2_intL t) (root_cont.comp hv) (fun _ _ => le_rfl)
  have hb : F2 1 = 2 := by norm_num [F2]
  rw [row2,F2_zero (sub_nonpos.mpr (show t ≤ 1 from ht.2)),sub_zero] at h
  simp only [energy,Function.comp_apply,root_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((F2_mono (show t ≤ 1 from ht.2)).trans_eq hb) (size_nn v))

theorem diff_kernel2 {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) (hw : w ≤ 1) :
    unit.mass (fun t => |G2 (t-u) - G2 (t-w)|) ≤ 2*F2 (w-u) := by
  let f := fun t => G2 (t-u)
  let g := fun t => G2 (t-w)
  let z := (Ioc (0:ℝ) w).indicator f
  have hf : IntegrableOn f unit.dom := G2_intR _
  have hg : IntegrableOn g unit.dom := G2_intR _
  have hz : IntegrableOn z unit.dom := hf.indicator measurableSet_Ioc
  have hm : unit.mass (fun t => |f t - g t|) = unit.mass (fun t => 2*z t - (f t - g t)) := by
    apply unit.mass_congr
    intro t ht
    rcases le_total t w with h'|h'
    · have he : z t = f t := indicator_of_mem (show t ∈ Ioc (0:ℝ) w from ⟨ht.1,h'⟩) f
      have h0 : g t = 0 := by unfold g G2;rw [G_zero (sub_nonpos.mpr h'),sq,zero_mul]
      rw [he,h0,sub_zero,abs_of_nonneg (show 0 ≤ f t from sq_nonneg _)]
      ring
    · rcases h'.eq_or_lt with e|e
      · subst t
        have he : z w = f w := indicator_of_mem (show w ∈ Ioc (0:ℝ) w from ⟨ht.1,le_rfl⟩) f
        have h0 : g w = 0 := by unfold g G2;rw [G_zero (sub_nonpos.mpr le_rfl),sq,zero_mul]
        rw [he,h0,sub_zero,abs_of_nonneg (show 0 ≤ f w from sq_nonneg _)]
        ring
      · have he : z t = 0 := indicator_of_notMem (show t ∉ Ioc (0:ℝ) w from
            fun hh => e.not_ge hh.2) f
        have hfg : f t ≤ g t := pow_le_pow_left₀ (G_nn _) (G_anti (sub_pos.mpr e) (sub_le_sub_left h _)) 2
        rw [he,abs_of_nonpos (sub_nonpos.mpr hfg)]
        ring
  have h1 : (∫ t in unit.dom, z t) = F2 (w-u) := by
    have hs : Ioc (0:ℝ) w ⊆ unit.dom := Ioc_subset_Ioc le_rfl hw
    unfold z f
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hs,
      ← intervalIntegral.integral_of_le (hu.trans h), intervalIntegral.integral_comp_sub_right,
      G2_int,F2_zero (sub_nonpos.mpr hu),sub_zero]
  have h2 : unit.mass g ≤ unit.mass f := by
    unfold f g
    rw [col2,col2,F2_zero (sub_nonpos.mpr (show (0:ℝ) ≤ w from hu.trans h)),
      F2_zero (sub_nonpos.mpr (show (0:ℝ) ≤ u from hu)),sub_zero,sub_zero]
    exact F2_mono (sub_le_sub_left h _)
  change unit.mass (fun t => |f t - g t|) ≤ _
  rw [hm,Cell.mass,integral_sub (g:=fun t => f t - g t) (hz.const_mul _) (hf.sub hg),
    integral_const_mul,integral_sub hf hg,h1]
  unfold Cell.mass at h2
  linarith only [h2]


theorem future_sq {v : ℝ → ℝ} (hv : Continuous v)
    {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) (hw : w ≤ 1) :
    (future v u-future v w)^2 ≤ (2*F2 (w-u))*energy v := by
  have hc := cauchy ((G_intR unit u).sub (G_intR unit w))
    (((G2_intR u).sub (G2_intR w)).abs) hv (by
      intro t ht
      dsimp only [Pi.sub_apply,G2]
      have hf := G_nn (t-u)
      have hg := G_nn (t-w)
      rcases le_total (G (t-u)) (G (t-w)) with ha|ha
      · nlinarith [neg_le_abs (G (t-u)^2-G (t-w)^2)]
      · nlinarith [le_abs_self (G (t-u)^2-G (t-w)^2)])
  simp only [Pi.sub_apply,sub_mul, Cell.mass, integral_sub (future_int hv u) (future_int hv w)] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (diff_kernel2 hu h hw) (energy_nn v))

end Strict
end Impact
