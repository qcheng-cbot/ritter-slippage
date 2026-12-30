import Impact.Gap.Convergence
/-!
For any piecewise constant driving signal, the regularized inverse
converges weakly to B times that signal. The half-open interval convention
also handles partition points correctly in the pointwise calculation.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

theorem F_deriv {a t : ℝ} (ht : a < t) :
    HasDerivAt (fun u => F (u-a)) (G (t-a)) t := by
  have h0 := sub_pos.mpr ht
  have hd := ((((hasDerivAt_id' t).sub_const a).rpow_const (p:=3/4)
    (Or.inl h0.ne')).const_mul (4/3))
  rw [G,posPow_of_nonneg _ h0.le]
  convert hd.congr_of_eventuallyEq (f₁:=fun u => F (u-a)) ?_ using 1
  · dsimp only
    rw [show (3:ℝ)/4-1= -1/4 by norm_num]
    ring
  · filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [F,posPow_of_nonneg _ (sub_nonneg.mpr (le_of_lt hu))]

def jump (a t : ℝ) := if a < t then B else 0

theorem jump_int (a : ℝ) : IntegrableOn (jump a) unit.dom := by
  have he : jump a = (Ioi a).indicator (fun _ => B) := by ext;simp [jump,Set.indicator]
  rw [he]
  exact (unit.intg continuous_const).indicator measurableSet_Ioi

theorem weak_F {a : ℝ} (ha : 0 ≤ a) :
    Weak (fun t => F (t-a)) (jump a) := by
  apply Weak.of_controlled (by fun_prop) (jump_int a)
  intro t ht
  change t ∈ Ioc (0:ℝ) 1 at ht
  have he (n : ℕ) : D (step n) (fun u => F (u-a)) t =
      ell (step n)*F (t-a) - ∫ u in (0:ℝ)..t, slope (step n) (t-u)*F (u-a) :=
    D_eq (step_pos n) ht.1.le ht.2 (by fun_prop)
  have h0 (n : ℕ) {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
      (∫ u in (0:ℝ)..b, slope (step n) (t-u)*F (u-a)) = 0 := by
    rw [intervalIntegral.integral_of_le hb]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => by
      rw [F_zero (sub_nonpos.mpr (hu.2.trans hba)),mul_zero]
  simp only [he,jump]
  split
  next h =>
    have hi : IntervalIntegrable (fun u => G (u-a)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).2
        (G_intR (⟨a,t,h⟩ : Cell) a)
    have he' (n : ℕ) : ell (step n)*F (t-a) -
        (∫ u in (0:ℝ)..t, slope (step n) (t-u)*F (u-a)) =
        ∫ u in a..t, ell (step n+(t-u))*G (u-a) := by
      have hi' : Continuous (fun u => slope (step n) (t-u)*F (u-a)) :=
        ((slope_cont (step_pos n)).comp (continuous_const.sub continuous_id)).mul (by fun_prop)
      rw [←intervalIntegral.integral_add_adjacent_intervals (hi'.intervalIntegrable 0 a)
        (hi'.intervalIntegrable a t),h0 n ha le_rfl,zero_add]
      have hh := integration (step_pos n) h.le (f:=fun u => F (u-a))
        (by fun_prop) hi (fun _ hu => F_deriv hu.1)
      simpa only [sub_self,F_zero le_rfl,mul_zero,zero_add] using hh
    simp only [he']
    have hh := smooth_limit h.le hi (fun _ _ => G_nn _) (shifted_int h)
    rwa [shifted h] at hh
  next h =>
    simp only [F_zero (sub_nonpos.mpr (le_of_not_gt h)),h0 _ ht.1.le (le_of_not_gt h),
      mul_zero,sub_zero]
    exact ⟨fun _ => ⟨le_rfl,le_rfl⟩,tendsto_const_nhds⟩

variable {ι : Type} [Fintype ι]

def response (r : Grid ι) (z : ι → ℝ) (t : ℝ) :=
  ∑ i, z i * (F (t-(r.cell i).a)-F (t-(r.cell i).b))
def source (r : Grid ι) (z : ι → ℝ) (t : ℝ) :=
  ∑ i, z i * (jump (r.cell i).a t - jump (r.cell i).b t)

theorem inverse (r : Grid ι) (z : ι → ℝ) : Weak (response r z) (source r z) := by
  apply Weak.sum (x:=fun i t => z i * (F (t-(r.cell i).a)-F (t-(r.cell i).b)))
    (y:=fun i t => z i * (jump (r.cell i).a t - jump (r.cell i).b t))
  intro i
  exact ((weak_F (r.ends i).1).sub (weak_F ((r.ends i).1.trans (r.cell i).lt.le))).scale _

theorem source_eq (r : Grid ι) (z : ι → ℝ) (i : ι) {t : ℝ} (ht : t ∈ (r.cell i).dom) :
    source r z t = z i * B := by
  unfold source
  rw [Finset.sum_eq_single i]
  · rw [jump,jump,if_pos ht.1,if_neg (not_lt_of_ge ht.2),sub_zero]
  · intro j _ hji
    have h : t ∉ (r.cell j).dom :=
      fun h => hji ((r.cover t (r.inside i ht)).unique h ht)
    rcases lt_or_ge (r.cell j).a t with h1|h1
    · have h2 : (r.cell j).b < t := lt_of_not_ge fun h2 => h ⟨h1,h2⟩
      rw [jump,jump,if_pos h1,if_pos h2,sub_self,mul_zero]
    · rw [jump,jump,if_neg (not_lt_of_ge h1),if_neg (not_lt_of_ge (h1.trans (r.cell j).lt.le)),
        sub_self,mul_zero]
  · simp

end Impact.Gap
