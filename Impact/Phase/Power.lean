import Impact.Phase.Quadratic
/-! A gain of 3/4 in the exponent between a local L¹ modulus and an
L² modulus squared. No integrality of the share is used. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Choice
open Strict hiding localize energy
open Relax hiding cut reflect

variable {p : ℝ → ℝ} {B : ℝ → ℝ → ℝ} {c r D h t u d A β : ℝ}

theorem Control.held (s : Control p c r D B) {v : ℝ → ℝ} (hv : Nice v) :
    Held (localize v c r) := by
  refine ⟨(cut_nice _ _).mul hv,fun t ht => ?_⟩
  have he : cut c r t = 0 := by_contra fun hn => ht (s.inside (outside s.radius hn))
  rw [localize,he,zero_mul]

theorem Control.core (s : Control p c r D B) : Held (localize p c r) :=
  s.held ⟨_,s.val⟩

theorem Control.step (s : Control p c r D B) (hh : 0 < h) (hu : h ≤ r/8) :
    Held (diff (localize p c r) h) := by
  have hg := s.core.nice
  refine ⟨(nice_shift hg _).sub hg,fun t ht => ?_⟩
  obtain ⟨h1,h2⟩ := cut_shift s.radius (mt (@s.inside t) ht) hh.le hu
  simp only [diff,localize,h1,h2,zero_mul,sub_zero]

theorem Control.small (s : Control p c r D B) (hh : 0 < h) (hu : h ≤ r/8) :
    Relax.Field (lip r*h) (fun t => diff (localize p c r) h t - localize (diff p h) c r t) := by
  have hf := s.held (v:=diff p h) ⟨_,diff_field s.val _⟩
  refine ⟨(s.step hh hu).nice.meas.sub hf.nice.meas,fun t => ?_⟩
  have he : diff (localize p c r) h t - localize (diff p h) c r t =
      (cut c r (t+h)-cut c r t)*p (t+h) := by unfold diff localize;ring
  rw [he,abs_mul]
  have hi := cut_lip s.radius c t (t+h)
  rw [add_sub_cancel_left,abs_of_pos hh] at hi
  exact (mul_le_of_le_one_right (abs_nonneg _) (s.val.bound _)).trans hi

theorem Control.couple (s : Control p c r D B) (hh : 0 < h) (hu : h ≤ r/8) (h1 : h ≤ 1) :
    coupled (localize (diff p h) c r) (diff (localize p c r) h) ≤
    D*h^(3/2:ℝ)*count p c r h + loss p B h := by
  have hf := s.held (v:=diff p h) ⟨_,diff_field s.val _⟩
  have hg := s.step hh hu
  have hc := changes_nice s.val c r h
  have hd := s.hold hh (by linarith) h1
  rw [count,loss,← Cell.mass_mul,← ((Nice.const _).mul hc).mass_add hd.nice]
  apply integral_mono_ae (coupled_eq hf.nice hg.nice).1 (((Nice.const _).mul hc).add hd.nice).ig
  filter_upwards [ae_restrict_of_ae (s.test h hh (by linarith))] with t ht
  rw [s.core.commute_even hg]
  change cut c r t * diff p h t * _ ≤ _ + diff p h t * B h t
  linarith only [ht]

theorem Control.energy (s : Control p c r D B) (hh : 0 < h) (hu : h ≤ r/8) (h1 : h ≤ 1) :
    Moving.energy (diff (localize p c r) h) ≤
      2*(D*h^(3/2:ℝ)*count p c r h + loss p B h)+8/3*(lip r*h)^2 := by
  have hf := s.held (v:=diff p h) ⟨_,diff_field s.val _⟩
  exact (absorb hf (s.step hh hu).nice).trans (add_le_add
    (mul_le_mul_of_nonneg_left (s.couple hh hu h1) (by norm_num)) (quadratic (s.small hh hu)))

theorem Control.gain (s : Control p c r D B) (hd : 0 < d) (hd1 : d ≤ 1) (hd2 : d ≤ r/8)
    (hb : 0 ≤ β) (hu : β < 1/2) (ha : 0 < A)
    (hs : ∀ h : ℝ, 0 < h → h ≤ d → count p c r h ≤ A*h^β) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ d →
      Moving.sq (diff (localize p c r) h) ≤ C*h^(3/4+β) := by
  obtain ⟨E,hE,he⟩ := s.loss_small hd hd1 hd2 hb hu ha hs
  have hp := s.pos
  let Y := 2*(D*A+E)+8/3*(lip r)^2
  have hy : 0 < Y := by unfold Y;positivity
  rw [show 3/4+β=1/2+β+1/4 by ring]
  apply s.core.gain hy (by positivity : 0 ≤ 1/2+β)
  intro h hh h'
  have h1 := h'.trans hd1
  have hr := h'.trans hd2
  refine ⟨s.step hh hr,(s.energy hh hr h1).trans ?_⟩
  have h2 : h^2 ≤ h^(3/2+β) := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    push_cast;linarith only [hu]
  unfold Y
  rw [show (1:ℝ)+(1/2+β) = 3/2+β by ring,mul_pow]
  linarith only [prod_power hp.le hh (hs _ hh h'),he _ hh h',
    mul_le_mul_of_nonneg_left h2 (sq_nonneg (lip r))]

end Impact.Phase

