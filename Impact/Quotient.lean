import Impact.Series
import Impact.Witness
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

theorem strict_pos : 0 < threshold := lt_trans (by norm_num) Witness.lower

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
