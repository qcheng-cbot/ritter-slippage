import Slippage.Signs

/- 47  Slim.Energy -/
section
/-! Young's inequality off the diagonal. All regularized integrals are finite. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Light
open Gap

def X (Y : ℝ → ℝ) (t : ℝ) := |Y t| / max 1 (P t)
def U (Y : ℝ → ℝ) (t : ℝ) := Q t * (X Y t)^3
def V (Y : ℝ → ℝ) (t : ℝ) := P t * (X Y t)^3
def H (Y : ℝ → ℝ) (t : ℝ) := b t * (Y t * |Y t|)
def chargeLoss (Y : ℝ → ℝ) (t : ℝ) := loss (b t) * |Y t|^3
def gap (Y : ℝ → ℝ) (r : ℝ × ℝ) :=
  2*(U Y r.1 * P r.2) + Q r.1 * V Y r.2 - 3*(H Y r.1 * Y r.2)

variable {Y F : ℝ → ℝ} {t s h : ℝ}

theorem X_nn (Y : ℝ → ℝ) (t : ℝ) : 0 ≤ X Y t := by unfold X; positivity
theorem X_eq (Y : ℝ → ℝ) (ht : t ∈ unit.closed) : |Y t| = P t * X Y t := by
  have hp : 0 < P t := zero_lt_one.trans_le (P_ge ht)
  rw [X,max_eq_right (P_ge ht),mul_div_cancel₀ _ hp.ne']

@[fun_prop] theorem cont_X (hh : Continuous Y) : Continuous (X Y) := by
  exact hh.abs.div (continuous_const.max cont_P)
    (fun t => (zero_lt_one.trans_le (le_max_left (1:ℝ) (P t))).ne')

@[fun_prop] theorem cont_U (hh : Continuous Y) : Continuous (U Y) := cont_Q.mul ((cont_X hh).pow 3)
@[fun_prop] theorem cont_V (hh : Continuous Y) : Continuous (V Y) := cont_P.mul ((cont_X hh).pow 3)
@[fun_prop] theorem cont_H (hh : Continuous Y) : Continuous (H Y) := cont_b.mul (hh.mul hh.abs)
@[fun_prop] theorem cont_ch (hh : Continuous Y) : Continuous (chargeLoss Y) :=
  (cont_loss.comp cont_b).mul (hh.abs.pow 3)

theorem gap_nn (Y : ℝ → ℝ) (ht : t ∈ unit.closed) (hs : s ∈ unit.closed) :
    0 ≤ gap Y (t,s) := by
  have v : H Y t * Y s ≤ b t * (|Y t| * |Y t|) * |Y s| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,H,abs_mul,abs_mul,abs_abs,abs_of_pos (b_pos ht)]
  rw [X_eq Y ht,X_eq Y hs] at v
  have hf : 0 < b t * P t^2 * P s :=
    mul_pos (mul_pos (b_pos ht) (pow_pos (zero_lt_one.trans_le (P_ge ht)) _))
      (zero_lt_one.trans_le (P_ge hs))
  have hv := mul_nonneg hf.le (mul_nonneg (sq_nonneg (X Y t-X Y s))
    (add_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (X_nn Y t)) (X_nn Y s)))
  simp only [gap,U,V,Q]
  linarith only [v,hv]

theorem gap_area (hh : 0 < h) (hy : Continuous Y) :
    0 ≤ 3*prodI (D h Y) (H Y) - 2*prodI (D h P) (U Y) - prodI (E h Q) (V Y) := by
  have hh' : 0 ≤ area unit unit h (gap Y) := by
    apply integral_nonneg_of_ae
    unfold rect
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (unit.meas.prod unit.meas)] with r hr
    exact mul_nonneg (wt_nn hh _) (gap_nn Y (unit.sub hr.1) (unit.sub hr.2))
  have cancel : prodI (H Y) Y = prodI (U Y) P ∧ prodI (H Y) Y = prodI Q (V Y) := by
    have he (t : ℝ) : H Y t * Y t = b t * |Y t|^3 := by
      unfold H
      rw [show |Y t|^3=|Y t|^2*|Y t| by ring,sq_abs]
      ring
    constructor <;> apply unit.mass_congr <;> intro t ht <;>
      rw [he,X_eq Y (unit.sub ht)] <;> simp only [U,V,Q] <;> ring
  rw [←diag_L hh (cont_H hy) hy,←diag_L hh (cont_U hy) cont_P,←diag_R hh cont_Q (cont_V hy)]
  unfold diag
  rw [←cancel.1,←cancel.2]
  have ha : area unit unit h (gap Y) =
      2*area unit unit h (fun r => U Y r.1 * P r.2) +
        area unit unit h (fun r => Q r.1 * V Y r.2) -
        3*area unit unit h (fun r => H Y r.1 * Y r.2) := by
    have hu := area_int unit unit hh (show Continuous (fun r : ℝ × ℝ => U Y r.1 * P r.2) by fun_prop)
    have hv := area_int unit unit hh (show Continuous (fun r : ℝ × ℝ => Q r.1 * V Y r.2) by fun_prop)
    have he := area_int unit unit hh (show Continuous (fun r : ℝ × ℝ => H Y r.1 * Y r.2) by fun_prop)
    unfold area
    rw [←integral_const_mul,←integral_const_mul,←integral_add (hu.const_mul 2) hv]
    refine Eq.trans ?_ (integral_sub ((hu.const_mul 2).add hv) (he.const_mul 3))
    exact integral_congr_ae (ae_of_all _ fun r => by dsimp [gap];ring)
  linarith only [ha,hh']

theorem compare (hi : Weak Y F) :
    2 * prodI (fun t => ell t*f t) (U Y) + prodI (fun t => ell (1-t)*g t) (V Y)
      ≤ 3 * prodI F (H Y) := by
  have hi' := (((hi.lim (cont_H hi.cf)).const_mul 3).sub
    ((weak_P.lim (cont_U hi.cf)).const_mul 2)).sub (weak_Q.right (cont_V hi.cf))
  have hu := ge_of_tendsto' hi' (fun n => gap_area (step_pos n) hi.cf)
  linarith only [hu]

end Impact.Light
end
end

/- 48  Slim.Apply -/
section
/-! A universal but less sharp bound using no volume-balance hypothesis. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Light
open Gap

private theorem reflection {k : ℝ → ℝ} (h : IntegrableOn (Gap.flip k) unit.dom) :
    IntegrableOn k unit.dom := by
  have he := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h).comp_sub_left 1
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
  simpa [Gap.flip] using he.symm

theorem estimate {Y Z : ℝ → ℝ} (h : Weak Y Z) :
    20*Gap.B*unit.mass (chargeLoss Y) ≤ prodI Z (H Y) := by
  have h1 := Strict.mul_on unit weak_P.ig (cont_U h.cf)
  have h2 := Strict.mul_on unit (reflection weak_Q.ig) (cont_V h.cf)
  have hlo : 0 ≤ unit.mass (chargeLoss Y) :=
    unit.mass_nn fun t _ => by unfold chargeLoss loss; positivity
  have hl : (3*(4443/50))*unit.mass (chargeLoss Y) ≤
      2*prodI (fun t => ell t*f t) (U Y) + prodI (fun t => ell (1-t)*g t) (V Y) := by
    unfold prodI
    rw [←Cell.mass_mul,←Cell.mass_mul]
    refine le_trans ?_ (le_of_eq (integral_add (h1.const_mul 2) h2))
    apply integral_mono_ae ((unit.intg (cont_ch h.cf)).const_mul _) ((h1.const_mul 2).add h2)
    filter_upwards [ae_restrict_mem unit.meas,ae_restrict_of_ae (Gap.ae_ne 1)] with t ht ht1
    have hh := mul_le_mul_of_nonneg_right (support ht.1 (lt_of_le_of_ne ht.2 ht1))
      (mul_nonneg (zero_lt_one.le.trans (P_ge (unit.sub ht))) (pow_nonneg (X_nn Y t) 3))
    simp only [chargeLoss,Pi.add_apply,U,V,Q,need,sideA,sideB,X_eq Y (unit.sub ht)] at hh ⊢
    linarith only [hh]
  linarith only [compare h,hl,mul_le_mul_of_nonneg_right Gap.B_le hlo]

variable {ι : Type} [Fintype ι]

private theorem field (r : Grid ι) (z : ι → ℝ) (u : Cell) :
    u.mass (response r z) = ∑ j, z j * W u (r.cell j) := by
  unfold response
  simp only [W_row,row]
  unfold Cell.mass
  rw [integral_finset_sum _ (fun i _ => u.intg (by fun_prop))]
  simp only [integral_const_mul]

theorem all_tables (r : Grid ι) (m : ι → Mix) : 0 ≤ 20*r.J m+r.D m := by
  let z : ι → ℝ := fun i => 20*(m i).z
  let Y := response r z
  let Z := source r z
  have hi : Weak Y Z := inverse r z
  have he : (∑ i, (m i).x * (r.cell i).mass Y) = 20*r.J m := by
    unfold Y
    simp only [field,Tiles.J,Tiles.mat,Finset.mul_sum,z]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hs : prodI Z (H Y) = 20*Gap.B*(∑ i, (m i).z * (r.cell i).mass (H Y)) := by
    unfold prodI
    rw [←r.sum_mass _ (Strict.mul_on unit hi.ig (cont_H hi.cf)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Cell.mass_mul,←Cell.mass_mul]
    refine Cell.mass_congr _ fun t ht => ?_
    simp only [Z,source_eq r z i ht,z]
    ring
  have ht := estimate hi
  rw [hs] at ht
  have hp := le_of_mul_le_mul_left ht (mul_pos (by norm_num) Gap.B_pos)
  have hv : (∑ i, (m i).z * (r.cell i).mass (H Y)) ≤
      r.D m + 20*r.J m + unit.mass (chargeLoss Y) := by
    rw [←he,←r.sum_mass _ (unit.intg (cont_ch hi.cf)),Tiles.D,←Finset.sum_add_distrib,
      ←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [←Cell.mass_mul,←Cell.mass_mul,←Cell.mass_const,←Cell.mass_add _ continuous_const
      (continuous_const.mul hi.cf),←Cell.mass_add _ (continuous_const.add (continuous_const.mul hi.cf))
      (cont_ch hi.cf)]
    apply Cell.mass_mono _ (continuous_const.mul (cont_H hi.cf))
      ((continuous_const.add (continuous_const.mul hi.cf)).add (cont_ch hi.cf))
    intro t h
    rw [mul_comm]
    exact mixed (unit.sub (r.inside i h)) (Y t) (m i)
  linarith only [hp,hv]

theorem continuous {v : ℝ → ℝ} (hv : Continuous v) :
    0 ≤ impact v + 1/20*expense v := by
  have ht : Tendsto (fun n => impact v+(F (2*step n)*expense v+1/20*expense v))
      atTop (𝓝 (impact v + 1/20*expense v)) := by
    simpa only [zero_mul,zero_add] using
      (((F_lim.mul_const (expense v)).add_const (1/20*expense v)).const_add (impact v))
  apply ge_of_tendsto' ht
  intro n
  let r := equal (n+1) n.succ_pos
  choose m hm using fun i => (r.cell i).fit hv
  have me : r.Mesh (step n) := by simpa only [step,Nat.cast_add,Nat.cast_one,Nat.cast_succ] using equal_mesh n.succ_pos
  have ha : |impact v-r.J m| ≤ F (2*step n)*expense v :=
    coarse r me hv _ _ (fun i => (hm i).1) (fun i => (hm i).2.1)
  have he : r.D m ≤ expense v := by
    rw [Tiles.D_eq,expense,←r.sum_mass _ (unit.intg (hv.pow 2)),←r.sum_mass _ (unit.intg hv.abs)]
    exact add_le_add (Finset.sum_le_sum fun i _ => (hm i).2.2.1)
      (Finset.sum_le_sum fun i _ => (hm i).2.2.2.le)
  linarith only [he,(abs_le.mp ha).1,all_tables r m]

theorem unbalanced {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1)) :
    0 ≤ (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
      (t-u)^(-(1:ℝ)/4) * (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
      (1/20)*((∫ t in (0:ℝ)..1, v t^2) + ∫ t in (0:ℝ)..1, |v t|) := by
  let x := v ∘ fun t => max 0 (min 1 t)
  have hx : Continuous x := hv.comp_continuous (by fun_prop)
    (fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have he : EqOn x v (Icc 0 1) := by
    intro t ht
    dsimp only [x,Function.comp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have h := continuous hx
  rw [impact_triangle hx he,expense_eq he] at h
  exact h

theorem upper : threshold ≤ 1/20 :=
  threshold_le ⟨by norm_num, fun _ hv => continuous hv.1⟩

end Impact.Light
end
end

