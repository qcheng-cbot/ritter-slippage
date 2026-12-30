import Impact.Adjoint
/-!
At a strictly positive global maximum of the inventory, the rate is
zero and the backward impact is strictly negative.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict
open Filter Topology

def stock (v : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, v s
variable {v : ℝ → ℝ} {t : ℝ}

theorem stock_deriv (hv : Continuous v) (t : ℝ) : HasDerivAt (stock v) (v t) t :=
  intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
    (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt

@[fun_prop] theorem stock_cont (hv : Continuous v) : Continuous (stock v) :=
  continuous_iff_continuousAt.2 fun t => (stock_deriv hv t).continuousAt

theorem stock_nonzero (hv : Continuous v) (hn : ∃ x ∈ Icc (0:ℝ) 1, v x ≠ 0) :
    ∃ x ∈ Icc (0:ℝ) 1, stock v x ≠ 0 := by
  by_contra! hh
  have he : EqOn v (fun _ => 0) (Ioo (0:ℝ) 1) := by
    intro x hx
    have h : stock v =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
      exact hh y hy
    exact (stock_deriv hv x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq h)
  have ht := he.closure hv continuous_const
  rw [closure_Ioo zero_lt_one.ne] at ht
  obtain ⟨x,hx,h⟩ := hn
  exact h (ht hx)

theorem stock_end (hv : Round v) : stock v 1 = 0 :=
  (unit.mass_eq v).symm.trans hv.2

theorem after_max (hv : Round v) (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : IsMaxOn (stock v) (Icc (0:ℝ) 1) t) (hp : 0 < stock v t)
    (u : ℝ) (hu : u ∈ Ico 0 t) :
    (∫ x in t..1, G (x-u)*v x) ≤ -stock v t := by
  let k := fun x => (x-u)^(-1/4:ℝ)
  let dk := fun x => 1 * (-1/4:ℝ) * (x-u)^((-1/4:ℝ)-1)
  let S := fun x => stock v x - stock v t
  have hz : ∀ x ∈ uIcc t 1, 0 < x-u := by
    rw [uIcc_of_le ht.2.le]
    exact fun _ hx => sub_pos.mpr (hu.2.trans_le hx.1)
  have hk : ∀ x ∈ uIcc t 1, HasDerivAt k (dk x) x := by
    intro x hx
    exact ((hasDerivAt_id' x).sub_const u).rpow_const (Or.inl (hz x hx).ne')
  have hdk : ContinuousOn dk (uIcc t 1) := by
    apply continuousOn_const.mul
    exact (continuous_id'.sub continuous_const).continuousOn.rpow_const fun x hx =>
      Or.inl (hz x hx).ne'
  have hS : ∀ x ∈ uIcc t 1, HasDerivAt S (v x) x :=
    fun x _ => (stock_deriv hv.1 x).sub_const _
  have hpos : 0 ≤ ∫ x in t..1, dk x * S x := by
    apply intervalIntegral.integral_nonneg ht.2.le
    intro x hx
    have h1 : dk x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (Real.rpow_nonneg (sub_nonneg.mpr (hu.2.le.trans hx.1)) _)
    have h2 : S x ≤ 0 := sub_nonpos.mpr (hm (show x ∈ Icc 0 1 from
      ⟨ht.1.le.trans hx.1,hx.2⟩))
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have he : (∫ x in t..1, G (x-u)*v x) = ∫ x in t..1, k x*v x := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only [k,G]
    rw [posPow_of_nonneg _ (hz x hx).le]
  rw [he,intervalIntegral.integral_mul_deriv_eq_deriv_mul hk hS
      hdk.intervalIntegrable (hv.1.intervalIntegrable _ _)]
  have hb : 1 ≤ k 1 := by
    unfold k
    have h := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hu.2.trans ht.2))
      (sub_le_self (1:ℝ) hu.1) (by norm_num : (-1/4:ℝ) ≤ 0)
    rwa [Real.one_rpow] at h
  have hs : S 1 = -stock v t := by unfold S;rw [stock_end hv,zero_sub]
  rw [hs,show S t = 0 from sub_self _, mul_zero,sub_zero]
  linarith only [hpos,mul_le_mul_of_nonneg_right hb hp.le]

theorem at_max_bound (hv : Round v) (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : IsMaxOn (stock v) (Icc (0:ℝ) 1) t) (hp : 0 < stock v t) :
    future v t ≤ -stock v t := by
  obtain ⟨M,hM,hb⟩ := bounded hv.1
  have h : ∀ u ∈ Ico (0:ℝ) t, future v u ≤ M * F (t-u) - stock v t := by
    intro u hu
    let f := fun x => G (x-u)*v x
    let c : Cell := ⟨0,t,ht.1⟩
    let d : Cell := ⟨t,1,ht.2⟩
    have h0t : IntegrableOn f c.dom := mul_on _ (G_intR _ _) hv.1
    have ht1 : IntegrableOn f d.dom := mul_on _ (G_intR _ _) hv.1
    have hh : c.mass f ≤ c.mass (fun x => M * G (x-u)) := by
      apply setIntegral_mono_on h0t ((G_intR _ _).const_mul M) c.meas
      intro x hx
      dsimp only [f]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((le_abs_self (v x)).trans (hb x
        ⟨hx.1.le,hx.2.trans ht.2.le⟩)) (G_nn _)
    rw [Cell.mass_mul,col,F_zero (sub_nonpos.mpr (show c.a ≤ u from hu.1)),sub_zero] at hh
    have hi := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 h0t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).2 ht1)
    rw [← c.mass_eq,← d.mass_eq] at hi
    have hu1 : c.mass f + d.mass f = unit.mass f := hi.trans (unit.mass_eq f).symm
    have he : d.mass f ≤ -stock v t := (d.mass_eq f).le.trans (after_max hv ht hm hp u hu)
    change unit.mass f ≤ M*F (c.b-u) - stock v t
    linarith only [hu1,hh,he]
  have hsub : closure (Ico (0:ℝ) t) ⊆ Icc (0:ℝ) 1 := by
    rw [closure_Ico ht.1.ne]
    exact Icc_subset_Icc le_rfl ht.2.le
  have hc : t ∈ closure (Ico (0:ℝ) t) := by
    rw [closure_Ico ht.1.ne]
    exact ⟨ht.1.le,le_rfl⟩
  have hs := le_on_closure (f:=future v) (g:= fun u => M*F (t-u)-stock v t)
    h ((future_cont hv.1).mono hsub) (by fun_prop) hc
  dsimp only at hs
  rw [sub_self,F_zero le_rfl,mul_zero] at hs
  linarith

theorem at_max (hv : Round v) (ht : t ∈ Ioo (0:ℝ) 1)
    (hm : IsMaxOn (stock v) (Icc (0:ℝ) 1) t) (hp : 0 < stock v t) :
    future v t < 0 :=
  (at_max_bound hv ht hm hp).trans_lt (neg_neg_of_pos hp)

theorem zero_with_sign (hv : Round v) (hp : ∃ x ∈ Icc (0:ℝ) 1, 0 < stock v x) :
    ∃ t ∈ Ioo (0:ℝ) 1, v t = 0 ∧ future v t < 0 := by
  obtain ⟨x,hx,hx'⟩ := hp
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx⟩ (stock_cont hv.1).continuousOn
  have h : 0 < stock v t := hx'.trans_le (hm hx)
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne ht.1 fun he => by rw [← he,stock,intervalIntegral.integral_same] at h; exact h.false
    · exact lt_of_le_of_ne ht.2 fun he => by rw [he,stock_end hv] at h; exact h.false
  exact ⟨t,ht',(hm.isLocalMax (Icc_mem_nhds ht'.1 ht'.2)).hasDerivAt_eq_zero (stock_deriv hv.1 _),
    at_max hv ht' hm h⟩

end Strict
end Impact
