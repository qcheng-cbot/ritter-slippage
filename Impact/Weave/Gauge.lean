import Impact.Weave.Chord
import Impact.Mesh.Law
/-! A monotone control for the oscillations of both supporting prices.
For the first estimate a Hölder modulus suffices. -/
noncomputable section
namespace Impact.Weave
open Set MeasureTheory Strict Choice Mesh Phase
open Relax hiding Hull
variable {m : ℝ → Mix} {h M : ℝ} {n : ℕ} {b : ℝ → ℝ} {i j : ℤ}

structure Gauge (m : ℝ → Mix) (h M : ℝ) (b : ℝ → ℝ) : Prop where
  large : 1 ≤ M
  mono : MonotoneOn b (Icc 0 1)
  budget : b 1 - b 0 ≤ M
  osc : ∀ {s u t : ℝ}, 0 ≤ s → s ≤ u → u ≤ t → t ≤ 1 → h ≤ t - s →
    |past (Z m) u - past (Z m) s| ≤ b t - b s ∧
    |future (X m) u - future (X m) s| ≤ b t - b s

def Controls (m : ℝ → Mix) (h M : ℝ) := ∃ b, Gauge m h M b

theorem basic_gauge (hm : Best m) (hn : Step n h) :
    Controls m h (3600 * n * rad h) := by
  let D := 3600*n*rad h
  have hp : 1 ≤ D := by
    unfold D
    linarith only [hn.eq,mul_le_mul_of_nonneg_left (rad_small hn.pos.le hn.le)
      (Nat.cast_nonneg (α:=ℝ) n)]
  refine ⟨fun t => D*t,hp,fun _ _ _ _ hu =>
    mul_le_mul_of_nonneg_left hu (zero_le_one.trans hp),by simp [D],?_⟩
  intro s u t hs hsu hut ht hst
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨hs.trans hsu,hut.trans ht⟩
  have hl : s ∈ Icc (0:ℝ) 1 := ⟨hs,(hsu.trans hut).trans ht⟩
  have hu' : rad (s-u) ≤ rad (t-s) :=
    rad_mono (by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hsu),
      abs_of_nonneg (sub_nonneg.mpr (hsu.trans hut))];linarith only [hut])
  have he : 1 ≤ (n:ℝ)*(t-s) := hn.eq.symm.trans_le
    (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))
  have hv : rad ((n:ℝ)*(t-s)) ≤ (n:ℝ)*(t-s) := by
    rw [rad_eq (zero_le_one.trans he)]
    exact (Real.rpow_le_rpow_of_exponent_le he (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hg := mul_le_mul_of_nonneg_right hv (rad_nn h)
  rw [←rad_mul,show (n:ℝ)*(t-s)*h = t-s by
     rw [mul_right_comm,hn.eq,one_mul]] at hg
  have hc : 3*1200*rad (s-u) ≤ D*t-D*s := by unfold D;linarith only [hu',hg]
  exact ⟨(pot' hm.profile.right hu hl).trans hc,(pot hm.profile.left hu hl).trans hc⟩

def mark (h : ℝ) (i : ℤ) := stop (node h 0 i)

theorem mark_ok (h : ℝ) (i : ℤ) : mark h i ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem mark_mono (hh : 0 < h) : Monotone (mark h) :=
  fun _ _ hij => (stop_shift (node_mono hh 0 hij)).1

theorem mark_eq (hn : Step n h) (hi : 0 ≤ i) (hj : i ≤ n) :
    mark h i = node h 0 i :=
  stop_in (by rw [node,sub_zero];exact mul_nonneg (by exact_mod_cast hi) hn.pos.le)
    (node_hi hn le_rfl hj)

theorem Gauge.hulls (hb : Gauge m h M b) (hm : Best m) (hn : Step n h)
    (hi : 0 ≤ i) (hij : i ≤ j) (hj : j < n) :
    ∃ y q, ∀ k, i ≤ k → k ≤ j →
    Hull y q (b (mark h (j+1)) - b (mark h i))
      (sample (X m) h 0 k) (sample (Z m) h 0 k) := by
  obtain ⟨L,hL⟩ := Choice.support hm.sched hm.zero
  refine ⟨past (Z m) (mark h i)+L,future (X m) (mark h i),?_⟩
  intro k hki hkj
  let c := tile hn.pos 0 k
  have he (f : ℝ → ℝ) (hf : Field 1200 f) : mean c f = sample f h 0 k := by
    have hw := sample_on hf (c:=c) (i:=k) (a:=0)
      (mark_eq hn (by omega) (by omega)).symm (mark_eq hn (by omega) (by omega)).symm hn.pos
    rw [mean,hw,tile_len,mul_div_cancel_left₀ _ hn.pos.ne']
  rw [← he _ hm.profile.left,← he _ hm.profile.right]
  have hmem (u : ℝ) (hu : u ∈ c.dom) : mark h i ≤ u ∧ u ≤ mark h (j+1) := by
    rw [mark_eq hn hi (by omega),mark_eq hn (by omega) (by omega)]
    exact ⟨(node_mono hn.pos 0 hki).trans hu.1.le,
      hu.2.trans (node_mono hn.pos 0 (show k+1 ≤ j+1 by omega))⟩
  have hc : c.dom ⊆ unit.dom := by
    intro u hu
    exact ⟨lt_of_le_of_lt (by rw [show c.a = node h 0 k from rfl,
      ←mark_eq hn (by omega) (by omega)];exact (mark_ok _ _).1) hu.1,
      (hmem u hu).2.trans (mark_ok _ _).2⟩
  apply mean_mem (hm.profile.left.ig.mono_set hc) (hm.profile.right.ig.mono_set hc)
  filter_upwards [ae_mono (Measure.restrict_mono hc (le_refl volume)) hL,ae_restrict_mem c.meas]
    with u hu hcu
  have hstep : h ≤ mark h (j+1) - mark h i := by
    rw [mark_eq hn hi (by omega),mark_eq hn (by omega) (by omega),node_add]
    linarith only [node_mono hn.pos 0 hij]
  have H := hb.osc (mark_ok _ _).1 (hmem u hcu).1 (hmem u hcu).2 (mark_ok _ _).2 hstep
  exact mix_mem hu (hm.sched.buy.cap u) (hm.sched.sell.cap u)
    (by rw [add_sub_add_right_eq_sub];exact H.1) H.2

end Impact.Weave
