import Impact.Continuity
/-!
Uniformly small inventories cannot approach the optimal quotient.
For the far part of the backward field use integration by parts, and
for the near part use the square-integrability of the kernel.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict

def floorS : ℝ := 1/500000
def cut : ℝ := 1/100000000

theorem cut_pos : 0 < cut := by norm_num [cut]

theorem cut_value : G cut = 100 := by
  have h : 0 ≤ cut := cut_pos.le
  rw [G,posPow_of_nonneg _ h]
  apply (pow_left_inj₀ (Real.rpow_nonneg h _) (by norm_num : (0:ℝ) ≤ 100)
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [←Real.rpow_mul_natCast h,show (-1/4:ℝ)*↑(4:ℕ) = -1 by norm_num,Real.rpow_neg_one]
  norm_num [cut]

theorem cut_mass : F2 cut = 1/5000 := by
  unfold F2
  rw [show Real.sqrt cut = 1/10000 from (Real.sqrt_eq_iff_eq_sq cut_pos.le (by norm_num)).mpr
    (by norm_num [cut])]
  norm_num

variable {v : ℝ → ℝ}

theorem far_upper (hv : Round v) (h : ∀ t ∈ unit.closed, |stock v t| ≤ floorS)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u+cut ≤ 1) :
    (∫ x in (u+cut)..1, G (x-u)*v x) ≤ 1/2500 := by
  let k := fun x => (x-u)^(-1/4:ℝ)
  let dk := fun x => 1 * (-1/4:ℝ) * (x-u)^((-1/4:ℝ)-1)
  let S := fun x => stock v x - floorS
  have hu0 := add_nonneg hu cut_pos.le
  have hz : ∀ x ∈ uIcc (u+cut) 1, 0 < x-u := by
    rw [uIcc_of_le hu1]
    intro x hx
    linarith only [hx.1,cut_pos]
  have hk : ∀ x ∈ uIcc (u+cut) 1, HasDerivAt k (dk x) x := by
    intro x hx
    exact ((hasDerivAt_id' x).sub_const u).rpow_const (Or.inl (hz x hx).ne')
  have hdk : ContinuousOn dk (uIcc (u+cut) 1) := by
    apply continuousOn_const.mul
    exact (continuous_id'.sub continuous_const).continuousOn.rpow_const fun x hx =>
      Or.inl (hz x hx).ne'
  have hS : ∀ x ∈ uIcc (u+cut) 1, HasDerivAt S (v x) x :=
    fun x _ => (stock_deriv hv.1 x).sub_const _
  have hpos : 0 ≤ ∫ x in (u+cut)..1, dk x * S x := by
    apply intervalIntegral.integral_nonneg hu1
    intro x hx
    have h1 : dk x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (Real.rpow_nonneg (by linarith only [cut_pos,hx.1]) _)
    exact mul_nonneg_of_nonpos_of_nonpos h1
      (sub_nonpos.mpr (abs_le.mp (h x ⟨hu0.trans hx.1,hx.2⟩)).2)
  have he : (∫ x in (u+cut)..1, G (x-u)*v x) = ∫ x in (u+cut)..1, k x*v x := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only [k,G]
    rw [posPow_of_nonneg _ (hz x hx).le]
  rw [he,intervalIntegral.integral_mul_deriv_eq_deriv_mul hk hS
      hdk.intervalIntegrable (hv.1.intervalIntegrable _ _)]
  have hk0 : k (u+cut) = 100 := by
    unfold k
    rw [add_sub_cancel_left, ←posPow_of_nonneg _ cut_pos.le]
    exact cut_value
  have hs : k 1*S 1 ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact Real.rpow_nonneg (by linarith only [cut_pos,hu1]) _
    · unfold S
      rw [stock_end hv]
      norm_num [floorS]
  rw [hk0]
  have h1 : -floorS ≤ stock v (u+cut) := (abs_le.mp (h _ ⟨hu0,hu1⟩)).1
  unfold S at *
  unfold floorS at *
  linarith only [hpos,hs,h1]

theorem far (hv : Round v) (h : ∀ t ∈ unit.closed, |stock v t| ≤ floorS)
    {u : ℝ} (hu : 0 ≤ u) :
    |∫ x in min (u+cut) 1..1, G (x-u)*v x| ≤ 1/2500 := by
  rw [abs_le]
  rcases le_total (u+cut) 1 with he|he
  · rw [min_eq_left he]
    refine ⟨?_,far_upper hv h hu he⟩
    have hn (x) (hx : x ∈ unit.closed) : |stock (-v) x| ≤ floorS := by
      simp only [stock,Pi.neg_apply,intervalIntegral.integral_neg,abs_neg]
      exact h _ hx
    have hh := far_upper (neg_round hv) hn hu he
    simp only [Pi.neg_apply,mul_neg,intervalIntegral.integral_neg] at hh
    linarith only [hh]
  · rw [min_eq_right he,intervalIntegral.integral_same]
    norm_num

theorem near_sq (hv : Continuous v) {u w : ℝ} (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hs : w ≤ u+cut) :
    (∫ x in (0:ℝ)..w, G (x-u)*v x)^2 ≤ (1/5000) * energy v := by
  let R := Ioc (0:ℝ) w
  have hr : MeasurableSet R := measurableSet_Ioc
  have sub : R ⊆ unit.dom := Ioc_subset_Ioc le_rfl hw'
  have hm := cauchy ((G_intR unit u).indicator hr) ((G2_intR u).indicator hr) hv (by
    intro t _
    by_cases h : t ∈ R
    · simp only [indicator_of_mem h,G2,le_refl]
    · simp [indicator_of_notMem h])
  have he : unit.mass (R.indicator (fun x => G2 (x-u))) = F2 (w-u) := by
    rw [Cell.mass,setIntegral_indicator hr, inter_eq_self_of_subset_right sub]
    change (∫ x in Ioc (0:ℝ) w, G2 (x-u)) = _
    rw [←intervalIntegral.integral_of_le hw,intervalIntegral.integral_comp_sub_right,
      G2_int,F2_zero (sub_nonpos.mpr hu),sub_zero]
  have hf : unit.mass (fun x => R.indicator (fun t => G (t-u)) x*v x) =
      ∫ x in (0:ℝ)..w, G (x-u)*v x := by
    simp only [Cell.mass,← indicator_mul_left, setIntegral_indicator hr,
      inter_eq_self_of_subset_right sub, intervalIntegral.integral_of_le hw,R]
  rw [he,hf] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right
    ((F2_mono (show w-u ≤ cut by linarith only [hs])).trans_eq cut_mass) (energy_nn v))

theorem stock_control (hv : Round v) (h : ∀ t ∈ unit.closed, |stock v t| ≤ floorS)
    {u : ℝ} (hu : u ∈ unit.dom) :
    (future v u)^2 ≤ 1/3125000 + energy v/2500 := by
  let w := min (u+cut) 1
  have h0 : 0 ≤ w := le_min (add_nonneg hu.1.le cut_pos.le) zero_le_one
  have h1 : w ≤ 1 := min_le_right _ _
  have hf := far hv h hu.1.le
  have hn := near_sq hv.1 hu.1.le h0 h1 (min_le_left _ _)
  let f := fun t => G (t-u) * v t
  have hi : IntegrableOn f unit.dom := future_int hv.1 u
  have hi0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).2
    (hi.mono_set (Ioc_subset_Ioc le_rfl h1))
  have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).2
    (hi.mono_set (Ioc_subset_Ioc h0 le_rfl))
  have he : future v u = (∫ x in (0:ℝ)..w, f x) + ∫ x in w..1, f x :=
    (unit.mass_eq f).trans (intervalIntegral.integral_add_adjacent_intervals hi0 hi1).symm
  rw [he]
  have hf' := sq_le_sq.mpr (hf.trans (le_abs_self _))
  change (∫ x in w..1, f x)^2 ≤ _ at hf'
  change (∫ x in (0:ℝ)..w, f x)^2 ≤ _ at hn
  nlinarith only [hf',hn,sq_nonneg ((∫ x in (0:ℝ)..w, f x)-(∫ x in w..1, f x))]

end Strict
end Impact
