import Slippage.Projection

/- 13  Impact.Adjoint -/
section
/-!
Continuity and sign of the backward impact at an inventory maximum.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict
open Filter Topology

def future (v : ℝ → ℝ) (u : ℝ) := unit.mass fun t => G (t-u) * v t

theorem bounded {v : ℝ → ℝ} (hv : Continuous v) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ unit.closed, |v t| ≤ M := by
  obtain ⟨M,h⟩ := (isCompact_Icc : IsCompact unit.closed).exists_bound_of_continuousOn hv.continuousOn
  exact ⟨max 1 M,le_max_left _ _,fun t ht => (h t ht).trans (le_max_right _ _)⟩

theorem mul_on (d : Cell) {f v : ℝ → ℝ} (hf : IntegrableOn f d.dom) (hv : Continuous v) :
    IntegrableOn (fun t => f t * v t) d.dom := by
  have h : IntegrableOn f d.closed := (integrableOn_Icc_iff_integrableOn_Ioc).2 hf
  exact (h.mul_continuousOn hv.continuousOn isCompact_Icc).mono_set d.sub

theorem abs_mass {f : ℝ → ℝ} (d : Cell) : |d.mass f| ≤ d.mass (fun t => |f t|) :=
  abs_integral_le_integral_abs

theorem future_int {v : ℝ → ℝ} (hv : Continuous v) (u : ℝ) :
    IntegrableOn (fun t => G (t-u) * v t) unit.dom := mul_on unit (G_intR _ _) hv

theorem diff_kernel {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) (hw : w ≤ 1) :
    unit.mass (fun t => |G (t-u) - G (t-w)|) ≤ 2*F (w-u) := by
  let f := fun t => G (t-u)
  let g := fun t => G (t-w)
  let z := (Ioc (0:ℝ) w).indicator f
  have hf : IntegrableOn f unit.dom := G_intR _ _
  have hg : IntegrableOn g unit.dom := G_intR _ _
  have hz : IntegrableOn z unit.dom := hf.indicator measurableSet_Ioc
  have hm : unit.mass (fun t => |f t - g t|) = unit.mass (fun t => 2*z t - (f t - g t)) := by
    apply unit.mass_congr
    intro t ht
    rcases le_total t w with h'|h'
    · have he : z t = f t := indicator_of_mem (show t ∈ Ioc (0:ℝ) w from ⟨ht.1,h'⟩) f
      have h0 : g t = 0 := G_zero (sub_nonpos.mpr h')
      rw [he,h0,sub_zero,abs_of_nonneg (show 0 ≤ f t from G_nn _)]
      ring
    · rcases h'.eq_or_lt with e|e
      · subst t
        have he : z w = f w := indicator_of_mem (show w ∈ Ioc (0:ℝ) w from ⟨ht.1,le_rfl⟩) f
        have h0 : g w = 0 := G_zero (sub_nonpos.mpr le_rfl)
        rw [he,h0,sub_zero,abs_of_nonneg (show 0 ≤ f w from G_nn _)]
        ring
      · have he : z t = 0 := indicator_of_notMem (show t ∉ Ioc (0:ℝ) w from
            fun hh => e.not_ge hh.2) f
        have hfg : f t ≤ g t := G_anti (sub_pos.mpr e) (sub_le_sub_left h _)
        rw [he,abs_of_nonpos (sub_nonpos.mpr hfg)]
        ring
  have h1 : (∫ t in unit.dom, z t) = F (w-u) := by
    have hs : Ioc (0:ℝ) w ⊆ unit.dom := Ioc_subset_Ioc le_rfl hw
    unfold z f
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hs,
      ← intervalIntegral.integral_of_le (hu.trans h), intervalIntegral.integral_comp_sub_right,
      G_int,F_zero (sub_nonpos.mpr hu),sub_zero]
  have h2 : unit.mass g ≤ unit.mass f := by
    unfold f g
    rw [col,col,F_zero (sub_nonpos.mpr (show unit.a ≤ w from hu.trans h)),
      F_zero (sub_nonpos.mpr (show unit.a ≤ u from hu)),sub_zero,sub_zero]
    exact F_mono (sub_le_sub_left h _)
  change unit.mass (fun t => |f t - g t|) ≤ _
  rw [hm,Cell.mass,integral_sub (g:=fun t => f t - g t) (hz.const_mul _) (hf.sub hg),
    integral_const_mul,integral_sub hf hg,h1]
  unfold Cell.mass at h2
  linarith only [h2]

theorem future_step {v : ℝ → ℝ} (hv : Continuous v) {M : ℝ} (hm : 1 ≤ M)
    (hM : ∀ t ∈ unit.closed, |v t| ≤ M) {u w : ℝ} (hu : 0 ≤ u) (h : u ≤ w) (hw : w ≤ 1) :
    |future v u - future v w| ≤ M * (2*F (w-u)) := by
  have hh := diff_kernel hu h hw
  unfold future Cell.mass
  rw [← integral_sub (future_int hv u) (future_int hv w)]
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by linarith))
  rw [← unit.mass_mul]
  apply setIntegral_mono_on ((future_int hv u).sub (future_int hv w)).abs
    (((G_intR _ _).sub (G_intR _ _)).abs.const_mul _) unit.meas
  intro t ht
  simp only [Pi.sub_apply,← sub_mul,abs_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hM t (unit.sub ht)) (abs_nonneg _)

theorem future_cont {v : ℝ → ℝ} (hv : Continuous v) :
    ContinuousOn (future v) (Icc 0 1) := by
  obtain ⟨M,hm,hM⟩ := bounded hv
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  have hc : Continuous (fun x : ℝ => M * (2*F |x-t|)) := by fun_prop
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=t)) ε he
  refine ⟨δ,hd,fun x hx hxt => ?_⟩
  have hq := hδ hxt
  simp only [sub_self,abs_zero,F_zero le_rfl,mul_zero,Real.dist_eq,sub_zero] at hq
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ ((le_abs_self _).trans_lt hq)
  rcases le_total x t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact future_step hv hm hM hx.1 h ht.2
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact future_step hv hm hM ht.1 h hx.2

end Strict
end Impact
end
end

/- 14  Impact.Inventory -/
section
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
end
end

/- 15  Impact.Variation -/
section
/-!
The exact change of the cost under a perturbation supported in a cell.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict
variable {v x y : ℝ → ℝ}

def past (y : ℝ → ℝ) (t : ℝ) := unit.mass fun s => G (t-s) * y s

theorem past_integrable (hx : Continuous x) (hy : Continuous y) :
    IntegrableOn (fun t => x t * past y t) unit.dom := by
  have he (t : ℝ) : x t * past y t = ∫ u in unit.dom, integrand x y (t,u) := by
    unfold past Cell.mass
    rw [← integral_const_mul]
    exact setIntegral_congr_fun unit.meas (fun u _ => by
      change x t * (G (t-u)*y u) = G (t-u)*(x t*y u)
      ring)
  simp only [he]
  exact (integrand_int unit unit hx hy).integral_prod_left

theorem future_integrable (hx : Continuous x) (hy : Continuous y) :
    IntegrableOn (fun t => y t * future x t) unit.dom := by
  have he (t : ℝ) : y t * future x t = ∫ u in unit.dom, integrand x y (u,t) := by
    unfold future Cell.mass
    rw [← integral_const_mul]
    exact setIntegral_congr_fun unit.meas (fun u _ => by
      change y t * (G (u-t)*x u) = G (u-t)*(x u*y t)
      ring)
  simp only [he]
  exact (integrand_int unit unit hx hy).integral_prod_right

theorem past_bound (hv : Continuous v) {M : ℝ} (hM : ∀ t ∈ unit.closed, |v t| ≤ M)
    (t : ℝ) (ht : t ∈ unit.dom) :
    |past (fun s => root (v s)) t| ≤ (M+1)*(4/3) := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM t (unit.sub ht))
  apply (abs_mass unit).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (unit_row_le ht) (by positivity))
  rw [← unit.mass_mul]
  apply setIntegral_mono_on
    (mul_on unit (G_intL _ _) (v:=fun s => root (v s)) (by fun_prop)).abs
    ((G_intL _ _).const_mul _) unit.meas
  intro u hu
  rw [abs_mul,abs_of_nonneg (G_nn _),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (G_nn _)
  nlinarith [sq_abs (root (v u)),root_sq (v u),hM u (unit.sub hu),sq_nonneg (|root (v u)|-1)]

def fee (x : ℝ) := x^2+|x|
def value (v : ℝ → ℝ) (s : ℝ) := impact v + s * expense v

theorem expense_fee (hv : Continuous v) : expense v = unit.mass (fun t => fee (v t)) :=
  (unit.mass_add (hv.pow 2) hv.abs).symm

def changeAt (v x : ℝ → ℝ) (s t : ℝ) :=
  x t * past (fun u => root (v u+x u)) t +
  (root (v t + x t) - root (v t)) * future v t +
  s * (fee (v t + x t) - fee (v t))

theorem change (hv : Continuous v) (hx : Continuous x) (s : ℝ) :
    IntegrableOn (changeAt v x s) unit.dom ∧
    value (v+x) s - value v s = unit.mass (changeAt v x s) := by
  let z := fun u => root (v u+x u)
  let y := fun u => root (v u)
  have hz : Continuous z := by unfold z;fun_prop
  have hy : Continuous y := by unfold y;fun_prop
  have ha := past_integrable hx hz
  have hb := future_integrable hv (hz.sub hy)
  have hc : Continuous (fun t => fee (v t + x t) - fee (v t)) := by unfold fee;fun_prop
  have hd := (unit.intg hc).const_mul s
  refine ⟨(ha.add hb).add hd,?_⟩
  have he1 : form unit unit (v+x) z =
      form unit unit v z + unit.mass (fun t => x t * past z t) := by
    rw [form_eq (x:=v+x) _ _ (hv.add hx) hz,form_eq _ _ hv hz]
    simp only [Pi.add_apply,add_mul,Cell.mass,past]
    exact integral_add (past_integrable hv hz) ha
  have he2 : form unit unit v z - form unit unit v y =
      unit.mass (fun t => (z t-y t) * future v t) := by
    rw [form_swap _ _ hv hz, form_swap _ _ hv hy]
    simp only [sub_mul,Cell.mass,future]
    exact (integral_sub (future_integrable hv hz) (future_integrable hv hy)).symm
  have he3 : expense (v+x) - expense v = unit.mass (fun t => fee (v t+x t)-fee (v t)) := by
    rw [expense_fee (v:=v+x) (hv.add hx), expense_fee hv]
    exact (unit.mass_sub (by simp only [fee,Pi.add_apply];fun_prop) (by unfold fee;fun_prop)).symm
  have he : unit.mass (changeAt v x s) = unit.mass (fun t => x t * past z t) +
      unit.mass (fun t => (z t-y t) * future v t) +
      s * unit.mass (fun t => fee (v t+x t)-fee (v t)) := by
    unfold Cell.mass
    rw [← integral_const_mul,← integral_add ha hb]
    exact integral_add (ha.add hb) hd
  rw [he]
  change form unit unit (v+x) z + s * expense (v+x) -
    (form unit unit v y+s * expense v) = _
  rw [he1,← he2,← he3]
  ring

theorem localize (c : Cell) (h : c.dom ⊆ unit.dom) (f : ℝ → ℝ)
    (h0 : ∀ t ∉ c.dom, f t = 0) : unit.mass f = c.mass f := by
  rw [Cell.mass,Cell.mass, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => h0 t (mt (@h t) ht)),setIntegral_eq_integral_of_forall_compl_eq_zero h0]

theorem change_zero (s : ℝ) {t : ℝ} (ht : x t = 0) : changeAt v x s t = 0 := by
  simp [changeAt,ht]

end Strict
end Impact
end
end

/- 16  Impact.Spike -/
section
/-!
A localized, volume-neutral perturbation with nonvanishing mean signal.
All constants are chosen for slack, not for numerical sharpness.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict

theorem inverse_root (x : ℝ) : root x * |root x| = x := by
  rcases le_total 0 x with h|h
  · rw [root_pos h,abs_of_nonneg (Real.sqrt_nonneg _),← sq,Real.sq_sqrt h]
  · rw [root_neg h,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _),neg_mul,← sq,
      Real.sq_sqrt (neg_nonneg.mpr h),neg_neg]

theorem holder (x y : ℝ) : (root x - root y)^2 ≤ 2*|x-y| := by
  have hl (a b : ℝ) : (a-b)^2 ≤ 2*abs (a*|a| - b*|b|) := by
    have h1 := le_abs_self (a*|a| - b*|b|)
    have h2 := neg_le_abs (a*|a| - b*|b|)
    rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
    · rw [abs_of_nonneg ha,abs_of_nonneg hb] at h1 h2 ⊢
      rcases le_total a b with he|he <;> nlinarith
    · rw [abs_of_nonneg ha,abs_of_nonpos hb] at h1 h2 ⊢
      nlinarith [sq_nonneg (a+b)]
    · rw [abs_of_nonpos ha,abs_of_nonneg hb] at h1 h2 ⊢
      nlinarith [sq_nonneg (a+b)]
    · rw [abs_of_nonpos ha,abs_of_nonpos hb] at h1 h2 ⊢
      rcases le_total a b with he|he <;> nlinarith
  simpa only [inverse_root] using hl (root x) (root y)

theorem spike (c : Cell) {e : ℝ} (he : 0 < e) :
    ∃ x, Continuous x ∧ (∀ t ∉ c.dom, x t = 0) ∧ c.mass x = 0 ∧
      (∀ t, |x t| ≤ 5*e^2) ∧ c.len*(e/5) ≤ c.mass (fun t => root (x t)) := by
  let w : Mix := ⟨⟨4/5,e,by norm_num,he.le⟩,
    ⟨1/5,2*e,by norm_num,by positivity⟩,by norm_num⟩
  obtain ⟨x,hx,h0,hm,hq,_,hb⟩ := local_path (r:=1/4) (by norm_num) c w
  have hw : w.x = 0 := by unfold w Mix.x Side.p;dsimp;ring
  have hs : w.z = 2*e/5 := by unfold w Mix.z Side.q;dsimp;ring
  rw [hw,mul_zero,mul_zero] at hm
  rw [hs] at hq
  refine ⟨x,hx,h0,hm,?_,?_⟩
  · intro t
    refine (hb t).trans_eq ?_
    change e^2+(2*e)^2 = 5*e^2
    ring
  · rw [hq]
    apply mul_le_mul_of_nonneg_left _ c.pos.le
    linarith only [mul_le_mul_of_nonneg_right (shape_lower 1 (r:=1/4) (by norm_num)) he.le]

theorem pointwise {a b P Q m e s R : ℝ} (hm : 0 < m) (he : 0 < e) (he' : e ≤ 1)
    (hs : 0 ≤ s) (ha : |a| ≤ (e/100)^2) (hb : |b| ≤ 5*e^2)
    (hP : |P| ≤ R) (hQ : |Q+m| ≤ m/100)
    (hsmall : (5*R+42*s)*e ≤ m/100) :
    b*P + (root (a+b)-root a)*Q + s*(fee (a+b)-fee a) ≤ m*e/10 - m*root b := by
  have ha' : |root a| ≤ e/100 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,root_sq]
    exact ha
  have hd : |root (a+b) - root b| ≤ 2*e/100 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (holder _ _).trans
    rw [add_sub_cancel_right]
    nlinarith
  have hdel : |root (a+b) - root a| ≤ 4*e := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (holder _ _).trans
    rw [add_sub_cancel_left]
    nlinarith
  have hQ' := mul_le_mul hdel hQ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hQ'
  have hm' := mul_le_mul_of_nonneg_left (show root b - (root (a+b)-root a) ≤ 3*e/100 by
    linarith only [abs_le.mp hd,abs_le.mp ha']) hm.le
  have hP' := mul_le_mul hb hP (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hP'
  have hfee : fee (a+b)-fee a ≤ 42*e^2 := by
    have h6 : |a+b| ≤ 6*e^2 := by linarith [abs_add_le a b,sq_nonneg e]
    have h0 : |a+b| ≤ 6 := by nlinarith
    have h' := mul_le_mul h6 h0 (abs_nonneg _) (by positivity)
    rw [← sq,sq_abs] at h'
    unfold fee
    linarith only [h',h6,sq_nonneg a,abs_nonneg a]
  linarith only [le_abs_self (b*P),hP',le_abs_self ((root (a+b)-root a)*(Q+m)),
    hQ',hm',mul_le_mul_of_nonneg_left hfee hs,mul_le_mul_of_nonneg_right hsmall he.le,
    mul_pos hm he]

end Strict
end Impact
end
end

/- 17  Impact.Descent -/
section
/-!
No nonzero continuous round trip can be a local cost minimizer, even
in the uniform topology. Both the volume constraint and continuity
are preserved exactly.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Strict
variable {v : ℝ → ℝ} {t s ε : ℝ}

theorem small_cell (hv : Continuous v) (ht : t ∈ Ioo (0:ℝ) 1) (hz : v t = 0)
    (hq : future v t < 0) (e : ℝ) (he : 0 < e) :
    ∃ c : Cell, c.dom ⊆ unit.dom ∧
      ∀ x ∈ c.dom, |v x| ≤ (e/100)^2 ∧ |future v x + (-future v t)| ≤ (-future v t)/100 := by
  have hn := neg_pos.mpr hq
  obtain ⟨a,ha,ha'⟩ := Metric.continuousAt_iff.mp (hv.continuousAt (x:=t))
    ((e/100)^2) (by positivity)
  obtain ⟨b,hb,hb'⟩ := Metric.continuousWithinAt_iff.mp (future_cont hv t (Ioo_subset_Icc_self ht))
    ((-future v t)/100) (by positivity)
  let h := min (min a b / 2) (1-t)
  have hp : 0 < h := lt_min (by positivity) (sub_pos.mpr ht.2)
  let c : Cell := ⟨t,t+h,by linarith⟩
  have hs : c.dom ⊆ unit.dom := Ioc_subset_Ioc ht.1.le
    (show t+h ≤ 1 by linarith [show h ≤ 1-t from min_le_right _ _])
  refine ⟨c,hs,fun x hx => ?_⟩
  have h1 : dist x t < min a b := by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx.1)]
    linarith [show x ≤ t+h from hx.2,show h ≤ min a b/2 from min_le_left _ _]
  have hu := ha' (h1.trans_le (min_le_left _ _))
  have hw := hb' (show x ∈ Icc 0 1 from unit.sub (hs hx)) (h1.trans_le (min_le_right _ _))
  rw [Real.dist_eq,hz,sub_zero] at hu
  rw [Real.dist_eq] at hw
  exact ⟨hu.le,hw.le⟩

theorem descent_pos (hv : Round v) (hs : 0 ≤ s) (hε : 0 < ε)
    (hp : ∃ x ∈ Icc (0:ℝ) 1, 0 < stock v x) :
    ∃ w, Round w ∧ (∀ t, |w t - v t| < ε) ∧ value w s < value v s := by
  obtain ⟨t,ht,hz,hq⟩ := zero_with_sign hv hp
  obtain ⟨M,hM,hb⟩ := bounded hv.1
  let m := -future v t
  have hm : 0 < m := neg_pos.mpr hq
  let R := (M+5+1)*(4/3)
  have hR : 0 < R := by unfold R; linarith
  let e := min (min 1 (ε/10)) (m/100/(5*R+42*s))
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have he'' : e ≤ ε/10 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : (5*R+42*s)*e ≤ m/100 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨c,hc,hnear⟩ := small_cell hv.1 ht hz hq e he
  obtain ⟨x,hx,hx0,hxm,hxb,hxs⟩ := spike c he
  have hm0 : unit.mass x = 0 := (localize c hc x hx0).trans hxm
  refine ⟨v+x, ⟨hv.1.add hx, ?_⟩,?_,?_⟩
  · exact (unit.mass_add hv.1 hx).trans (by rw [hv.2,hm0,add_zero])
  · intro u
    rw [Pi.add_apply,add_sub_cancel_left]
    nlinarith [hxb u]
  · have hb' : ∀ u ∈ unit.closed, |v u+x u| ≤ M+5 := by
      intro u hu
      exact (abs_add_le _ _).trans (add_le_add (hb _ hu) (by nlinarith [hxb u]))
    have hi := change hv.1 hx s
    have h0 : ∀ u ∉ c.dom, changeAt v x s u = 0 := fun u hu => change_zero s (hx0 u hu)
    have hg : Continuous (fun u => m*e/10 - m*root (x u)) := by fun_prop
    have hle : c.mass (changeAt v x s) ≤ c.mass (fun u => m*e/10 - m*root (x u)) := by
      apply setIntegral_mono_on (hi.1.mono_set hc) (c.intg hg) c.meas
      intro u hu
      exact pointwise hm he he' hs (hnear _ hu).1 (hxb u)
        (past_bound (hv.1.add hx) hb' u (hc hu)) (hnear _ hu).2 hsmall
    rw [c.mass_sub (g:=fun t => m * root (x t)) continuous_const (continuous_const.mul (root_cont.comp hx)),
      c.mass_const,c.mass_mul] at hle
    apply sub_neg.mp
    rw [hi.2,localize c hc _ h0]
    linarith only [hle,mul_le_mul_of_nonneg_left hxs hm.le,mul_pos (mul_pos c.pos hm) he]

theorem neg_round (hv : Round v) : Round (-v) := by
  refine ⟨hv.1.neg, ?_⟩
  simp only [Cell.mass,Pi.neg_apply,integral_neg]
  exact neg_eq_zero.mpr hv.2

theorem neg_value (v : ℝ → ℝ) (s : ℝ) : value (-v) s = value v s := by
  have he (x : ℝ) : root (-x) = -root x := by unfold root;rw [neg_neg];ring
  simp only [value,impact,form,integrand,expense,Pi.neg_apply,he,neg_mul_neg,neg_sq,abs_neg]

theorem descent (hv : Round v) (hn : ∃ t ∈ Icc (0:ℝ) 1, v t ≠ 0) (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ w, Round w ∧ (∀ t, |w t - v t| < ε) ∧ value w s < value v s := by
  obtain ⟨x,hx,h⟩ := stock_nonzero hv.1 hn
  rcases lt_or_gt_of_ne h with h|h
  · have hh : 0 < stock (-v) x := by
      simp only [stock,Pi.neg_apply,intervalIntegral.integral_neg]
      exact neg_pos.mpr h
    obtain ⟨w,hw,ha,hb⟩ := descent_pos (neg_round hv) hs hε ⟨x,hx,hh⟩
    refine ⟨-w,neg_round hw,fun t => ?_,?_⟩
    · rw [Pi.neg_apply,show -w t-v t = -(w t-(-v) t) by simp;ring,abs_neg]
      exact ha t
    · rw [neg_value]
      rwa [neg_value] at hb
  · exact descent_pos hv hs hε ⟨x,hx,h⟩

theorem strict_cost (h : Safe s) (hv : Round v) (hn : ∃ t ∈ Icc (0:ℝ) 1, v t ≠ 0) :
    0 < impact v + s*expense v := by
  obtain ⟨w,hw,_,hl⟩ := descent hv hn h.1 zero_lt_one
  exact (h.2 _ hw).trans_lt hl

end Strict
end Impact
end
end

