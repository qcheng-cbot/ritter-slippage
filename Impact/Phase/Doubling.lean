import Impact.Phase.Control
/-! The signed error in the local comparison. Doubling the step and
shifting one integral gives a cancellation to second order. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize
open Relax hiding cut reflect

def penalty (p : ℝ → ℝ) (B : ℝ → ℝ → ℝ) (h t : ℝ) := diff p h t * B h t
def loss (p : ℝ → ℝ) (B : ℝ → ℝ → ℝ) (h : ℝ) := unit.mass (penalty p B h)
variable {p v : ℝ → ℝ} {B : ℝ → ℝ → ℝ} {c r D h t u : ℝ}

theorem diff_field (hp : Relax.Field 1 p) (h : ℝ) :
    Relax.Field 2 (diff p h) := by
  refine ⟨(hp.meas.comp (measurable_id.add measurable_const)).sub hp.meas,fun t => ?_⟩
  apply (abs_sub _ _).trans
  linarith only [hp.bound t,hp.bound (t+h)]

theorem changes_nice (hp : Relax.Field 1 p) (c r h : ℝ) : Nice (changes p c r h) :=
  Nice.ind ⟨2,continuous_abs.measurable.comp (diff_field hp h).meas,fun _ =>
    (abs_abs _).trans_le ((diff_field hp h).bound _)⟩ measurableSet_Ioo

theorem changes_held (hp : Relax.Field 1 p) (hs : win c r ⊆ unit.dom) (h : ℝ) :
    Held (changes p c r h) :=
  ⟨changes_nice hp _ _ _,fun t ht => indicator_of_notMem (mt (@hs t) ht) _⟩

theorem whole (hv : Held v) : (∫ t, v t) = unit.mass v :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hv.off).symm

theorem Control.hold (s : Control p c r D B) (hh : 0 < h) (hu : h ≤ r/4) (h1 : h ≤ 1) :
    Held (penalty p B h) := by
  refine ⟨⟨_,(diff_field s.val h).times (s.borel _ hh hu h1)⟩,fun t ht => ?_⟩
  have he : cut c r t = 0 := by_contra fun hn => ht (s.inside (outside s.radius hn))
  rw [penalty,s.off h _ he,mul_zero]

theorem Control.uniform (s : Control p c r D B) (hh : 0 < h) (hu : h ≤ r/4) (h1 : h ≤ 1) :
    |loss p B h| ≤ 2*D := by
  have he : Relax.Field (2*D) (penalty p B h) := (diff_field s.val h).times (s.borel _ hh hu h1)
  refine abs_integral_le_integral_abs.trans ((integral_mono he.ig.abs (Nice.const _).ig
    he.bound).trans_eq ?_)
  exact (unit.mass_const _).trans (by rw [unit_len];ring)

theorem Control.double_point (s : Control p c r D B) (hh : 0 < h)
    (hu : h ≤ r/8) (h1 : h ≤ 1) (t : ℝ) :
    |penalty p B (2*h) t-(2*penalty p B h t+2*penalty p B h (t+h))| ≤
      D*h^(3/2:ℝ)*(changes p c r h t+changes p c r h (t+h)) := by
  by_cases he : cut c r t ≠ 0 ∨ cut c r (t+h) ≠ 0
  · have hi : t ∈ win c r ∧ t+h ∈ win c r := by
      rcases he with he|he
      · have ht : t ∈ win c (r/2) := by_contra fun hn => he (cut_off s.radius hn)
        exact ⟨outside s.radius he,by constructor <;> linarith [ht.1,ht.2]⟩
      have ht : t+h ∈ win c (r/2) := by_contra fun hn => he (cut_off s.radius hn)
      exact ⟨by constructor <;> linarith [ht.1,ht.2],outside s.radius he⟩
    have hx := s.two h hh (by linarith) h1 _ hi.1
    have ha : penalty p B (2*h) t-(2*penalty p B h t+2*penalty p B h (t+h)) =
        (B (2*h) t-2*B h t)*diff p h t + (B (2*h) t-2*B h (t+h))*diff p h (t+h) := by
      simp only [penalty,diff,show t+h+h=t+2*h by ring];ring
    rw [ha,changes,indicator_of_mem hi.1,indicator_of_mem hi.2,mul_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hx.fst (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hx.snd (abs_nonneg _))
  push Not at he
  simp only [penalty,s.off _ _ he.1,s.off _ _ he.2,mul_zero,add_zero,sub_zero,abs_zero]
  exact mul_nonneg (mul_nonneg s.pos.le (by positivity))
    (add_nonneg (changes_nn _ _ _ _ _) (changes_nn _ _ _ _ _))

theorem Control.double (s : Control p c r D B) (hh : 0 < h)
    (hu : h ≤ r/8) (h1 : 2*h ≤ 1) :
    |loss p B (2*h)-4*loss p B h| ≤ 2*D*h^(3/2:ℝ)*count p c r h := by
  have ht := s.hold hh (by linarith) (by linarith)
  have ht2 := s.hold (show 0 < 2*h by positivity) (by linarith) h1
  have hn := changes_held s.val s.inside h
  have hm : (∫ t, penalty p B (2*h) t-(2*penalty p B h t+2*penalty p B h (t+h))) =
      loss p B (2*h)-4*loss p B h := by
    have hi : Integrable (fun t => 2*penalty p B h t+2*penalty p B h (t+h)) :=
      (ht.ig.const_mul _).add ((ht.ig.comp_add_right h).const_mul _)
    rw [integral_sub ht2.ig hi,
      integral_add (ht.ig.const_mul _) ((ht.ig.comp_add_right h).const_mul _),
      integral_const_mul,integral_const_mul,integral_add_right_eq_self,whole ht2,whole ht,loss,loss]
    ring
  rw [←hm]
  apply abs_integral_le_integral_abs.trans
  refine (integral_mono (ht2.ig.sub ((ht.ig.const_mul _).add ((ht.ig.comp_add_right h).const_mul _))).abs
    ((hn.ig.add (hn.ig.comp_add_right h)).const_mul _) (s.double_point hh hu (by linarith))).trans_eq ?_
  simp only [Pi.add_apply,integral_const_mul]
  rw [integral_add hn.ig (hn.ig.comp_add_right h),integral_add_right_eq_self,whole hn,count]
  ring

end Impact.Phase

