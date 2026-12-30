import Impact.Gap.Weak
/-!
Uniform domination for the regularized integrals against nonnegative
derivatives. The right endpoint is a null set.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def Controlled (u : ℕ → ℝ) (x : ℝ) : Prop :=
  (∀ n, 0 ≤ u n ∧ u n ≤ x) ∧ Tendsto u atTop (𝓝 x)

theorem Weak.of_controlled {f g : ℝ → ℝ} (hf : Continuous f) (hg : IntegrableOn g unit.dom)
    (h : ∀ t ∈ unit.dom, Controlled (fun n => D (step n) f t) (g t)) : Weak f g :=
  weak_of_bounded hf hg (fun n _ ht => (h _ ht).1 n) (fun _ ht => (h _ ht).2)

theorem ell_control {x : ℝ} (hx : 0 < x) :
    Controlled (fun n => ell (step n+x)) (ell x) := by
  constructor
  · intro n
    exact ⟨ell_nn (add_nonneg (step_pos n).le hx.le),
      Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_left (step_pos n).le) (by norm_num)⟩
  · have he : Tendsto (fun n => step n+x) atTop (𝓝 x) := by
      simpa using step_lim.add_const x
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')).tendsto.comp he

theorem ae_ne (t : ℝ) : ∀ᵐ u : ℝ ∂volume, u ≠ t := by
  simp [ae_iff]

theorem smooth_limit {a t : ℝ} (ha : a ≤ t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a t) (hn : ∀ u ∈ Icc a t, 0 ≤ g u)
    (hi : IntervalIntegrable (fun u => ell (t-u) * g u) volume a t) :
    Controlled (fun n => ∫ u in a..t, ell (step n+(t-u))*g u)
      (∫ u in a..t, ell (t-u)*g u) := by
  have h0 (n : ℕ) : IntervalIntegrable (fun u => ell (step n+(t-u))*g u) volume a t := by
    apply hg.continuousOn_mul
    rw [uIcc_of_le ha]
    exact fun u hu => (deriv_ell (step_pos n) hu.2).continuousAt.continuousWithinAt
  have hp (n : ℕ) (u : ℝ) (hu : u ∈ Icc a t) :
      0 ≤ ell (step n+(t-u))*g u :=
    mul_nonneg (ell_nn (add_nonneg (step_pos n).le (sub_nonneg.mpr hu.2))) (hn _ hu)
  have hle (n : ℕ) (u : ℝ) (hu : u ∈ Ioo a t) :
      ell (step n+(t-u))*g u ≤ ell (t-u)*g u :=
    mul_le_mul_of_nonneg_right ((ell_control (sub_pos.mpr hu.2)).1 n).2 (hn _ (Ioo_subset_Icc_self hu))
  constructor
  · exact fun n => ⟨intervalIntegral.integral_nonneg ha (hp n),
      intervalIntegral.integral_mono_on_of_le_Ioo ha (h0 n) hi (hle n)⟩
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F:=fun n u => ell (step n+(t-u))*g u) (f:=fun u => ell (t-u)*g u) _ ?_ ?_ hi ?_
    · exact Eventually.of_forall fun n => (intervalIntegrable_iff.mp (h0 n)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [ae_ne t] with u hut hu
      rw [uIoc_of_le ha] at hu
      rw [Real.norm_eq_abs,abs_of_nonneg (hp n u (Ioc_subset_Icc_self hu))]
      exact hle n _ ⟨hu.1,lt_of_le_of_ne hu.2 hut⟩
    · filter_upwards [ae_ne t] with u hut hu
      rw [uIoc_of_le ha] at hu
      exact (ell_control (sub_pos.mpr (lt_of_le_of_ne hu.2 hut))).2.mul_const _

theorem weak_one : Weak (fun _ => 1) ell := by
  apply Weak.of_controlled continuous_const ell_int
  intro t ht
  change t ∈ Ioc (0:ℝ) 1 at ht
  have he (n : ℕ) : D (step n) (fun _ => 1) t = ell (step n+t) := by
    rw [D_eq (step_pos n) ht.1.le ht.2 continuous_const,
      integration (step_pos n) ht.1.le continuous_const
        (g:=fun _ => 0) intervalIntegrable_const (fun u _ => hasDerivAt_const u _)]
    simp only [sub_zero,mul_one,mul_zero,intervalIntegral.integral_zero,add_zero]
  simp only [he]
  exact ell_control ht.1

end Impact.Gap
