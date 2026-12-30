import Slippage.Trade

/- 32  Impact.Quotient -/
section
/-!
The quotient in Ritter's Definition 5, and the product of possibly unequal
slippage coefficients. These theorems are proved from the interval model,
without importing an analytic claim from the paper.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Ritter

def A (v : ℝ → ℝ) := ∫ t in (0:ℝ)..1, v t ^ 2
def B (v : ℝ → ℝ) := ∫ t in (0:ℝ)..1, |v t|
def nonzero (v : ℝ → ℝ) := ∃ t ∈ Icc (0:ℝ) 1, v t ≠ 0
def trip (v : ℝ → ℝ) := ContinuousOn v (Icc 0 1) ∧ (∫ t in (0:ℝ)..1, v t) = 0

def quotients : Set ℝ := {q | ∃ v, trip v ∧ nonzero v ∧
  q = -triangle v / (Real.sqrt (A v) * Real.sqrt (B v))}

def permitted (η σ : ℝ) := ∀ v, trip v → 0 ≤ triangle v + η*A v + σ*B v

variable {v : ℝ → ℝ}

theorem pos (h : trip v) (hv : nonzero v) : 0 < A v ∧ 0 < B v := by
  obtain ⟨t,ht,ht'⟩ := hv
  exact ⟨intervalIntegral.integral_pos zero_lt_one (h.1.pow 2) (fun _ _ => sq_nonneg _)
      ⟨t,ht,sq_pos_of_ne_zero ht'⟩,
    intervalIntegral.integral_pos zero_lt_one h.1.abs (fun _ _ => abs_nonneg _)
      ⟨t,ht,abs_pos.mpr ht'⟩⟩

def dilate (k : ℝ) (v : ℝ → ℝ) (t : ℝ) := k^2 * v t

theorem trip_mul (h : trip v) (k : ℝ) : trip (dilate k v) := by
  refine ⟨continuousOn_const.mul h.1, ?_⟩
  rw [dilate_eq,intervalIntegral.integral_const_mul,h.2,mul_zero]
where dilate_eq : dilate k v = fun t => k^2*v t := rfl

theorem A_mul (k : ℝ) : A (dilate k v) = k^4 * A v := by
  unfold A dilate
  simp only [mul_pow,intervalIntegral.integral_const_mul,← pow_mul]

theorem B_mul (k : ℝ) : B (dilate k v) = k^2 * B v := by
  simp only [B,dilate,abs_mul,abs_of_nonneg (sq_nonneg k),intervalIntegral.integral_const_mul]

theorem root_mul {k : ℝ} (hk : 0 ≤ k) (a : ℝ) : root (k^2*a) = k * root a := by
  rw [root,root, ← mul_neg,Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hk, mul_sub]

theorem triangle_mul {k : ℝ} (hk : 0 ≤ k) : triangle (dilate k v) = k^3 * triangle v := by
  unfold triangle dilate
  simp_rw [← root_formula,root_mul hk]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  simp_rw [mul_left_comm ((t-_) ^ (-1/4:ℝ)) k, intervalIntegral.integral_const_mul]
  ring

theorem zero_case (h : ¬ nonzero v) : triangle v = 0 ∧ A v = 0 ∧ B v = 0 := by
  unfold nonzero at h
  push Not at h
  have hh (f : ℝ → ℝ) (hf : ∀ t ∈ Icc 0 1, f t = 0) : (∫ t in (0:ℝ)..1, f t) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hf _ (Ioc_subset_Icc_self ht)
  refine ⟨hh _ (fun t ht => ?_),hh _ (fun t ht => ?_),hh _ (fun t ht => ?_)⟩ <;>
    dsimp only <;> rw [h t ht] <;> simp

theorem upper_criterion {s : ℝ} (hs : 0 ≤ s) :
    RitterSafe s ↔ 2*s ∈ upperBounds quotients := by
  constructor
  · rintro ⟨_,H⟩ _ ⟨v,h,hv,rfl⟩
    obtain ⟨ha,hb⟩ := pos h hv
    let a := Real.sqrt (A v)
    let b := Real.sqrt (B v)
    have pa : 0 < a := Real.sqrt_pos.2 ha
    have pb : 0 < b := Real.sqrt_pos.2 hb
    have ea : a^2 = A v := Real.sq_sqrt ha.le
    have eb : b^2 = B v := Real.sq_sqrt hb.le
    have ht := trip_mul h (b/a)
    have hh : 0 ≤ triangle (dilate (b/a) v) + s * (A (dilate (b/a) v) + B (dilate (b/a) v)) :=
      H _ ht.1 ht.2
    rw [triangle_mul (div_pos pb pa).le,A_mul,B_mul,← ea,← eb] at hh
    have he : (b/a)^3 * triangle v + s * ((b/a)^4*a^2 + (b/a)^2*b^2) =
        (b/a)^3 * (triangle v + 2*s*(a*b)) := by field_simp;ring
    rw [he] at hh
    exact (div_le_iff₀ (mul_pos pa pb)).2 (by
      change -triangle v ≤ 2*s*(a*b)
      linarith only [nonneg_of_mul_nonneg_right hh (pow_pos (div_pos pb pa) 3)])
  · intro H
    refine ⟨hs,fun v h1 h2 => ?_⟩
    change 0 ≤ triangle v + s*(A v + B v)
    by_cases hv : nonzero v
    · obtain ⟨ha,hb⟩ := pos ⟨h1,h2⟩ hv
      have he := (div_le_iff₀ (mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb))).mp
        (H (show -triangle v / (Real.sqrt (A v)*Real.sqrt (B v)) ∈ quotients from
          ⟨v,⟨h1,h2⟩,hv,rfl⟩))
      have ham := sq_nonneg (Real.sqrt (A v) - Real.sqrt (B v))
      rw [sub_sq,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] at ham
      linarith only [he,mul_nonneg hs ham]
    · obtain ⟨ht,ha,hb⟩ := zero_case hv
      simp [ht,ha,hb]

theorem strict_pos : 0 < threshold := lt_trans (by norm_num) Illustration.lower

theorem xi_lub : IsLUB quotients (2*threshold) := by
  apply isLUB_iff_le_iff.2
  intro b
  by_cases hb : 0 ≤ b
  · have he := (upper_criterion (show 0 ≤ b/2 by positivity))
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exact_cut] at he
    exact (show 2*threshold ≤ b ↔ threshold ≤ b/2 by constructor <;> intro h <;> linarith).trans he
  · refine iff_of_false (by linarith [strict_pos]) ?_
    intro h
    have hs := (upper_criterion (s:=0) le_rfl).2 (fun _ hx =>
      (h hx).trans (by linarith))
    exact strict_pos.not_ge ((exact_cut 0).1 hs)

theorem xi : sSup quotients = 2 * ∑' k, (Series.term k:ℝ) := by
  rw [Series.exact_series.tsum_eq]
  have hn : quotients.Nonempty := by
    by_contra h
    have he : (0:ℝ) ∈ upperBounds quotients := fun _ hx => (h ⟨_,hx⟩).elim
    linarith [xi_lub.2 he,strict_pos]
  exact xi_lub.csSup_eq hn

theorem transfer {η σ k : ℝ} (hk : 0 < k) (h : permitted η σ) :
    permitted (k*η) (σ/k) := by
  intro v hv
  have hh := h _ (trip_mul hv k)
  rw [triangle_mul hk.le,A_mul,B_mul] at hh
  have he : k^3*triangle v + η*(k^4*A v) + σ*(k^2*B v) =
      k^3*(triangle v + k*η*A v + σ/k*B v) := by field_simp
  rw [he] at hh
  exact nonneg_of_mul_nonneg_right hh (pow_pos hk 3)

theorem permitted_equal {s : ℝ} (hs : 0 ≤ s) : permitted s s ↔ RitterSafe s := by
  unfold permitted trip RitterSafe A B
  simp only [hs,true_and,and_imp]
  constructor
  · intro h v h1 h2
    linarith only [h v h1 h2]
  · intro h v h1 h2
    linarith only [h v h1 h2]

theorem product_criterion {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    permitted η σ ↔ threshold^2 ≤ η*σ := by
  let x := Real.sqrt (η*σ)
  have hx : 0 < x := Real.sqrt_pos.2 (mul_pos hη hσ)
  have he : x^2 = η*σ := Real.sq_sqrt (mul_pos hη hσ).le
  have hh : permitted η σ ↔ permitted x x := by
    constructor
    · intro h
      have ht := transfer (div_pos hx hη) h
      rw [div_mul_cancel₀ _ hη.ne',show σ/(x/η) = x by field_simp;linarith] at ht
      exact ht
    · intro h
      have ht := transfer (div_pos hη hx) h
      rw [div_mul_cancel₀ _ hx.ne',show x/(η/x) = σ by field_simp;linarith] at ht
      exact ht
  rw [hh,permitted_equal hx.le,exact_cut,← he]
  exact (sq_le_sq₀ threshold_nn hx.le).symm

end Ritter
end Impact
end
end

/- 33  Impact.Nonattainment -/
section
/-!
At the boundary every nontrivial continuous round trip still has
strictly positive cost. The supremum in (44) is never a maximum.
-/

noncomputable section
open Set MeasureTheory
namespace Impact

namespace Ritter

theorem strict_boundary {v : ℝ → ℝ} (h : trip v) (hn : nonzero v) :
    0 < triangle v + threshold * (A v+B v) := by
  let x := v ∘ fun t => max 0 (min 1 t)
  have hx : Continuous x := h.1.comp_continuous (by fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have he : EqOn x v (Icc 0 1) := by
    intro t ht
    dsimp only [x,Function.comp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  obtain ⟨t,ht,hv⟩ := hn
  have hh := Strict.strict_cost threshold_safe ⟨hx,(unit_eq he).trans h.2⟩
    ⟨t,ht,by rwa [he ht]⟩
  rw [impact_triangle hx he, expense_eq he] at hh
  exact hh

theorem strict_quotient {q : ℝ} (hq : q ∈ quotients) : q < 2*threshold := by
  obtain ⟨v,h,hn,rfl⟩ := hq
  obtain ⟨ha,hb⟩ := pos h hn
  let a := Real.sqrt (A v)
  let b := Real.sqrt (B v)
  have pa : 0 < a := Real.sqrt_pos.2 ha
  have pb : 0 < b := Real.sqrt_pos.2 hb
  have ea : a^2 = A v := Real.sq_sqrt ha.le
  have eb : b^2 = B v := Real.sq_sqrt hb.le
  have hk := div_pos pb pa
  have hn' : nonzero (dilate (b/a) v) := by
    obtain ⟨t,ht,hv⟩ := hn
    exact ⟨t,ht,mul_ne_zero (pow_ne_zero _ hk.ne') hv⟩
  have hh := strict_boundary (trip_mul h _) hn'
  rw [triangle_mul hk.le,A_mul,B_mul,← ea,← eb] at hh
  have he : (b/a)^3 * triangle v + threshold * ((b/a)^4*a^2+(b/a)^2*b^2) =
      (b/a)^3 * (triangle v + 2*threshold*(a*b)) := by field_simp;ring
  rw [he] at hh
  apply (div_lt_iff₀ (mul_pos pa pb)).2
  change -triangle v < 2*threshold*(a*b)
  linarith only [pos_of_mul_pos_right hh (pow_pos hk 3).le]

theorem nonattainment : sSup quotients ∉ quotients := by
  rw [xi,Series.exact_series.tsum_eq]
  exact fun h => (strict_quotient h).false

end Ritter
end Impact
end
end

/- 34  Consequences for the normalized problem -/
open Set MeasureTheory
namespace Impact.Ritter

noncomputable def critical : ℝ := ∑' k, (Series.term k : ℝ)
noncomputable def cost (v : ℝ → ℝ) (s : ℝ) := triangle v + s*(A v + B v)

theorem critical_eq : critical = threshold := Series.exact_series.tsum_eq

theorem exact (s : ℝ) :
    (∀ v, trip v → 0 ≤ cost v s) ↔ critical ≤ s := by
  by_cases hs : 0 ≤ s
  · rw [critical_eq,← exact_cut]
    simp only [RitterSafe,hs,true_and,trip,cost,A,B,and_imp]
  have hn := lt_of_not_ge hs
  rw [critical_eq]
  refine iff_of_false ?_ (not_le.mpr (hn.trans strict_pos))
  intro h
  have h0 : RitterSafe 0 := by
    refine ⟨le_rfl, fun v hv hz => ?_⟩
    have hh := h v ⟨hv,hz⟩
    by_cases he : nonzero v
    · obtain ⟨ha,hb⟩ := pos ⟨hv,hz⟩ he
      rw [zero_mul,add_zero]
      exact hh.trans
        (by unfold cost;linarith only [mul_neg_of_neg_of_pos hn (add_pos ha hb)])
    · rw [(zero_case he).1,zero_mul,add_zero]
  exact strict_pos.not_ge ((exact_cut 0).1 h0)

theorem profitable (s : ℝ) :
    (∃ v, trip v ∧ cost v s < 0) ↔ s < critical := by
  rw [←not_le,←exact]
  push Not
  rfl

theorem strict_at_cut {v : ℝ → ℝ} (hv : trip v) (hn : nonzero v) :
    0 < cost v critical := by
  rw [critical_eq]
  exact strict_boundary hv hn

theorem improve {v : ℝ → ℝ} (h : trip v) (hn : nonzero v)
    {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ u, trip u ∧ (∀ t ∈ Icc (0:ℝ) 1, |u t - v t| < ε) ∧ cost u s < cost v s := by
  let x := v ∘ fun t => max 0 (min 1 t)
  have hx : Continuous x := h.1.comp_continuous (by fun_prop)
    (fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  have he : EqOn x v (Icc 0 1) := by
    intro t ht
    dsimp only [x,Function.comp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  obtain ⟨t,ht,hv⟩ := hn
  obtain ⟨u,hu,hc,hb⟩ := Strict.descent ⟨hx,(unit_eq he).trans h.2⟩
    ⟨t,ht,by rwa [he ht]⟩ hs hε
  have eu : EqOn u u (Icc 0 1) := fun _ _ => rfl
  refine ⟨u,⟨hu.1.continuousOn,(unit_eq eu).symm.trans hu.2⟩,
    fun r hr => by rw [←he hr];exact hc _,?_⟩
  unfold Strict.value at hb
  rw [impact_triangle hu.1 eu,expense_eq eu,impact_triangle hx he,expense_eq he] at hb
  exact hb

theorem unequal {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) :
    permitted η σ ↔ critical^2 ≤ η*σ := by
  rw [critical_eq,product_criterion hη hσ]


end Impact.Ritter

open Set MeasureTheory Impact

theorem slippage_criterion (s : ℝ) :
    (∀ v : ℝ → ℝ, ContinuousOn v (Icc 0 1) →
      (∫ t in (0:ℝ)..1, v t) = 0 →
      0 ≤ (∫ t in (0:ℝ)..1, v t * ∫ u in (0:ℝ)..t,
        (t - u) ^ (-(1:ℝ) / 4) *
        (if 0 ≤ v u then Real.sqrt (v u) else -Real.sqrt (-v u))) +
        s * ((∫ t in (0:ℝ)..1, v t ^ 2) + ∫ t in (0:ℝ)..1, |v t|)) ↔
    (∑' k : ℕ, (Series.term k : ℝ)) ≤ s := by
  simpa only [Ritter.trip, Ritter.cost, Ritter.A, Ritter.B, Ritter.critical,
    triangle, and_imp] using Ritter.exact s

theorem slippage_error (k : ℕ) :
    let q := ((∑ i ∈ Finset.range (k+1), Series.term i : ℚ) : ℝ)
    q ≤ (∑' k : ℕ, (Series.term k : ℝ)) ∧ (∑' k : ℕ, (Series.term k : ℝ)) ≤ q + 4/(8:ℝ)^k := by
  dsimp only
  rw [Rat.cast_sum, Series.finite_sum, Series.exact_series.tsum_eq]
  have ⟨hl,hu⟩ := Series.tail k
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at hu
  constructor <;> linarith


theorem slippage_nonnegative (k : ℕ) : 0 ≤ Series.term k := by
  exact_mod_cast Series.term_nn k

theorem slippage_positive : (2192:ℝ) / 100000 < ∑' k, (Series.term k : ℝ) := by
  exact Illustration.lower.trans_eq Series.exact_series.tsum_eq.symm

#print axioms slippage_criterion
#print axioms slippage_error
#print axioms slippage_positive
#print axioms slippage_nonnegative
#print axioms Ritter.profitable
#print axioms Ritter.xi
#print axioms Ritter.unequal
#print axioms Ritter.strict_at_cut
#print axioms Ritter.nonattainment
#print axioms Ritter.improve

