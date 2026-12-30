import Impact.Phase.Average
/-! The buying share has a continuous representative on a neighborhood.
The global extension is auxiliary and is only identified on that window. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {f : ℝ → ℝ} {c R d D r L l M K : ℝ}

def weak (x : ℝ) := |x|^expo

theorem weak_nn (x : ℝ) : 0 ≤ weak x := Real.rpow_nonneg (abs_nonneg _) _
@[simp] theorem weak_zero : weak 0 = 0 := by simp [weak,Real.zero_rpow expo_pos.ne']
theorem weak_swap (a b : ℝ) : weak (a-b) = weak (b-a) := by rw [weak,weak,abs_sub_comm]
theorem weak_tri (a b c : ℝ) : weak (a-c) ≤ weak (a-b)+weak (b-c) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le a b c) expo_pos.le).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) expo_pos.le expo_le)

structure Mild (f : ℝ → ℝ) (D : ℝ) : Prop where
  pos : 0 < D
  reg : ∀ t u, |f u - f t| ≤ D*weak (u-t)

theorem Mild.cont (h : Mild f D) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr ?_
  have hc : Continuous (fun y => D*weak (y-x)) := by
    unfold weak;fun_prop (disch:=exact expo_pos.le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ => 0)
    (h:=fun y => D*weak (y-x)) tendsto_const_nhds
  · simpa using (hc.continuousAt (x:=x)).tendsto
  · exact Eventually.of_forall (fun _ => dist_nonneg)
  exact Eventually.of_forall fun y => by rw [Real.dist_eq];apply h.reg

theorem Strong.mild (s : Strong f d D) (hr : 2*r ≤ d) (c : ℝ)
    (hf : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    ∃ g E, Mild g E ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧
      ∀ᵐ t : ℝ, t ∈ win c r → g t = f t := by
  let S := {t | t ∈ win c r ∧ point f t}
  let E := 2*factor D+Real.sqrt D
  have he : 0 < E := by have hl := factor_pos s.pos;unfold E;positivity
  have hz (x) (hx : x ∈ S) (y) (hy : y ∈ S) : |f y-f x| ≤ E*weak (y-x) := by
    rcases lt_trichotomy x y with h|h|h
    · rw [weak,abs_of_pos (sub_pos.mpr h)]
      exact s.compare hx.2 hy.2 h (by linarith [hx.1.1,hy.1.2])
    · rw [h,sub_self,sub_self,abs_zero,weak_zero,mul_zero]
    rw [abs_sub_comm,weak_swap,weak,abs_of_pos (sub_pos.mpr h)]
    exact s.compare hy.2 hx.2 h (by linarith [hx.1.2,hy.1.1])
  obtain ⟨g,hg,hb,ha⟩ := envelope weak_nn weak_zero weak_swap weak_tri zero_le_one he
    (v:=f) (S:=S) (fun t _ => hf t) hz
  exact ⟨g,E,⟨he,hb⟩,hg,(points s.base.ig).mono fun t ht hw => ha t ⟨hw,ht⟩⟩

variable {m : ℝ → Mix} {a b : ℝ → ℝ}

theorem Patch.represent (w : Patch m a b L c R d l M K) :
    ∃ g E r, Mild g E ∧ 0 < r ∧ r ≤ R ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧
      ∀ᵐ t : ℝ, t ∈ win c r → g t = share m t := by
  have hR := w.radius
  obtain ⟨_,_,h⟩ := w.control hR le_rfl
  obtain ⟨_,_,k⟩ := w.control (show 0 < R/8 by positivity) (by linarith)
  obtain ⟨D,s⟩ := twice h k
  let r := length (R/8)/2
  have hr : 0 < r := half_pos s.size
  have h1 : r ≤ R/8/4 := by unfold r;linarith [length_le (R/8)]
  have hf (t) : 0 ≤ localize (share m) c (R/8) t ∧ localize (share m) c (R/8) t ≤ 1 :=
    ⟨mul_nonneg (cut_nn _ _ _) (m t).buy.dn,(le_abs_self _).trans ((locField w.p _ _).bound _)⟩
  obtain ⟨g,E,hg,he,hf'⟩ := s.mild (show 2*r ≤ length (R/8) by unfold r;linarith) c hf
  refine ⟨g,E,r,hg,hr,by linarith,he,?_⟩
  filter_upwards [hf'] with t ht
  intro ht'
  rw [ht ht',localize,cut_in (by positivity) (win_mono h1 ht'),one_mul]

end Impact.Phase

