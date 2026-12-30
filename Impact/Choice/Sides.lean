import Impact.Choice.Zone
/-! From the cubic estimates to the hypotheses of local rigidity. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Choice
open Relax

open Moving Strict

variable {x z : ℝ → ℝ} {c R m M L d u t : ℝ}

theorem Zone.mem (H : Zone x z L c R m M d) (ht : t ∈ win c (2*R)) : t ∈ unit.dom := by
  obtain ⟨ha,hb⟩ := H.inside t ht
  exact ⟨H.margin.trans_le ha,by change t ≤ 1;linarith [H.margin]⟩

theorem Zone.same (H : Zone x z L c R m M d) (ht : t ∈ win c (2*R)) (hu : u ∈ win c (2*R))
    (hp : Good x z L m t) (hq : Good x z L m u) (he : side z u = side z t) :
    |x u-x t| ≤ levelK M m * Real.sqrt |u-t| ∧
    |z u-z t| ≤ levelK M m * Real.sqrt |u-t| := by
  have ht' := unit.sub (H.mem ht)
  have hu' := unit.sub (H.mem hu)
  have hf : 0 < z t ↔ 0 < z u := by
    rw [←side_sign (H.mem ht),←side_sign (H.mem hu),he]
  have hy := past_mod H.vz ht' hu'
  have hY : |past z t+L-(past z u+L)| ≤ 3*M*Real.sqrt |u-t| := by
    rw [add_sub_add_right_eq_sub];exact hy
  have hv := hp.1.same hq.1 H.low hp.2.2 hq.2.2 (H.vz.bound _) (H.vz.bound _) hf hY
    (future_mod H.vx ht' hu')
  have hs : |z u-z t| ≤ rootK M m * Real.sqrt |u-t| := hv.trans_eq (by unfold rootK;ring)
  have hM := H.high
  have hh := rootK_pos H.low hM
  have hj := mul_nonneg hh.le (Real.sqrt_nonneg |u-t|)
  unfold levelK
  refine ⟨?_,by linarith only [hs,mul_nonneg hM.le hj]⟩
  rw [hp.2.1,hq.2.1]
  apply (bill_diff (H.vz.bound u) (H.vz.bound t)).trans
  linarith only [mul_le_mul_of_nonneg_left hs hM.le,hj]

def rateK (M m R : ℝ) := levelK M m+2*M/Real.sqrt R

theorem levelK_pos (hm : 0 < m) (hM : 0 < M) : 0 < levelK M m :=
  mul_pos (by positivity) (rootK_pos hm hM)

theorem Zone.pair (H : Zone x z L c R m M d) (ht : t ∈ win c R) (hp : Good x z L m t) :
    Tracks (side z) x (smallK m) M (rateK M m R) t ∧
    Tracks (side z) z (smallK m) M (rateK M m R) t := by
  have hi : t ∈ win c (2*R) := win_mono (by linarith [H.radius]) ht
  have hs := side_sign (z:=z) (H.mem hi)
  have hK := (levelK_pos H.low H.high).le
  constructor
  · refine ⟨?_,H.vx.bound _,?_,to_Same H.vx H.radius ht hK ?_⟩
    · rw [hp.2.1,billRate,abs_mul,abs_abs,←pow_two]
      exact (min_le_right _ _).trans (pow_le_pow_left₀ H.low.le hp.2.2 2)
    · rwa [hp.2.1,signed_bill]
    filter_upwards [H.ok] with u hu
    exact fun hx he => (H.same hi hx hp (hu hx) he).1
  refine ⟨(min_le_left _ _).trans hp.2.2,H.vz.bound _,hs,to_Same H.vz H.radius ht hK ?_⟩
  filter_upwards [H.ok] with u hu
  exact fun hx he => (H.same hi hx hp (hu hx) he).2

theorem Zone.law (H : Zone x z L c R m M d) :
    Law (side z) x z (fun t => t ∈ win c R ∧ Good x z L m t)
      c R (smallK m) M (rateK M m R) d := by
  have hn : Nice z := ⟨_,H.vz⟩
  have hw : win c R ⊆ win c (2*R) := win_mono (by linarith [H.radius])
  have hM := H.high
  have hk := levelK_pos H.low hM
  refine ⟨side_flag hn,⟨_,H.vx⟩,hn,H.radius,H.margin,smallK_pos H.low,hM,
    by unfold rateK;positivity,fun t ht => H.inside t (hw ht),?_,
    fun _ ht => H.pair ht.1 ht.2, fun _ _ ht hu => ht.2.swaps hu.2⟩
  filter_upwards [H.ok] with t ht
  exact fun hi => ⟨hi,ht (hw hi)⟩

def OneWay (x : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ r m : ℝ, 0 < r ∧ 0 < m ∧ win c r ⊆ unit.dom ∧
    ((∀ᵐ t : ℝ, t ∈ win c r → m ≤ x t) ∨ (∀ᵐ t : ℝ, t ∈ win c r → x t ≤ -m))

theorem Zone.one_way (H : Zone x z L c R m M d) : OneWay x c := by
  obtain ⟨r,a,hr,hu,ha,hs⟩ := H.law.flat
  have hw : win c r ⊆ win c (2*R) := win_mono (by linarith [H.radius])
  refine ⟨r,smallK m,hr,smallK_pos H.low,fun _ ht => H.mem (hw ht),?_⟩
  rcases ha with rfl|rfl
  · right
    filter_upwards [H.ok,hs] with t ht h0
    intro hi
    have hx := (H.pair (win_mono hu hi) (ht (hw hi))).1
    have h' := hx.small
    rw [abs_of_nonpos (le_of_not_gt (mt hx.sign.mpr (by rw [h0 hi];norm_num)))] at h'
    linarith only [h']
  left
  filter_upwards [H.ok,hs] with t ht h1
  intro hi
  have hx := (H.pair (win_mono hu hi) (ht (hw hi))).1
  exact hx.small.trans_eq (abs_of_pos (hx.sign.mp (h1 hi)))

end Impact.Choice
