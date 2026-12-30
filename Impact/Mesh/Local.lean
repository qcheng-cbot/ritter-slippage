import Impact.Mesh.Hull
import Impact.Phase.Holder
/-! A single supporting pair of fields controls every subcell in a time window.
No representative of a branch, and no division by an active root, is needed. -/
noncomputable section
open Set MeasureTheory Filter
namespace Impact.Mesh
open Choice Strict Phase
open Relax hiding Hull

variable {m : ℝ → Mix} {w : Mix} {a b y q δ t r : ℝ}

theorem mix_mem (h : Minimum y q w) (ha : w.buy.z ≤ 24) (hb : w.sell.z ≤ 24)
    (hy : |y-a| ≤ δ) (hq : |q-b| ≤ δ) : Hull a b δ w.x w.z := by
  intro U V C H0
  have first :
      w.buy.d*(U*billRate w.buy.z + V*w.buy.z) ≤ w.buy.d*C := by
    rcases w.buy.dn.eq_or_lt with he|hp
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (H0 _ ⟨(abs_of_nonneg w.buy.zn).trans_le ha,
      y,q,h.buy hp,hy,hq⟩) hp.le
  have second :
      w.sell.d*(U*billRate (-w.sell.z) + V*(-w.sell.z)) ≤ w.sell.d*C := by
    rcases w.sell.dn.eq_or_lt with he|hp
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (H0 _ ⟨by rwa [abs_neg,abs_of_nonneg w.sell.zn],
      y,q,h.sell hp,hy,hq⟩) hp.le
  have third : 0 ≤ (1-w.buy.d-w.sell.d)*C := by
    have hn : 0 ≤ 1-w.buy.d-w.sell.d := by linarith only [w.space]
    rcases hn.eq_or_lt with he|hp
    · simp [← he]
    have he := (mul_eq_zero.mp h.tight.2.2).resolve_left hp.ne'
    have hw : Wins y q 0 := fun u => by simpa [H] using
      (show (0:ℝ) ≤ H y q u by linarith only [h u,he])
    exact mul_nonneg hn (by simpa [billRate] using H0 0 ⟨by norm_num,y,q,hw,hy,hq⟩)
  simp only [billRate,abs_neg,abs_of_nonneg w.buy.zn,abs_of_nonneg w.sell.zn,
    Mix.x,Mix.z,Side.p,Side.q] at first second ⊢
  linarith only [first,second,third]

def mean (c : Cell) (f : ℝ → ℝ) := c.mass f / c.len

theorem mean_mem {x z : ℝ → ℝ} {c : Cell} (hx : IntegrableOn x c.dom)
    (hz : IntegrableOn z c.dom) (h : ∀ᵐ u ∂volume.restrict c.dom, Hull y q δ (x u) (z u)) :
    Hull y q δ (mean c x) (mean c z) := by
  intro U V C h0
  have hc : IntegrableOn (fun _ => C) c.dom :=
    c.intg continuous_const
  have he : c.mass (fun u => U*x u + V*z u) ≤ c.mass (fun _ => C) :=
    integral_mono_ae ((hx.const_mul U).add (hz.const_mul V)) hc
      (h.mono fun _ hu => hu U V C h0)
  rw [Cell.mass_const,Cell.mass,integral_add (hx.const_mul U) (hz.const_mul V),
    integral_const_mul,integral_const_mul] at he
  rw [mean,mean,← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ c.pos]
  simpa only [Cell.mass,mul_comm C] using he

structure Profile (x z : ℝ → ℝ) : Prop where
  left : Field 1200 x
  right : Field 1200 z
  window : ∀ t ∈ unit.closed, ∀ r : ℝ, ∃ y q : ℝ,
    ∀ c : Cell, c.dom ⊆ unit.dom → (∀ u ∈ c.dom, |t-u| ≤ |r|) →
    Hull y q (3600 * rad r) (mean c x) (mean c z)

structure Best (m : ℝ → Mix) : Prop where
  sched : Schedule 24 m
  size : 1/4000 ≤ B m
  norm : A m = B m
  zero : I m + threshold*(A m+B m) = 0

theorem exists_best : ∃ m, Best m := by
  obtain ⟨m,h,b,e,u⟩ := Relax.attained
  have hw : Real.sqrt 512 ≤ 24 := by
    rw [Real.sqrt_le_iff]
    norm_num
  exact ⟨m,⟨⟨{ h.buy with cap := fun t => (h.buy.cap t).trans hw },
    { h.sell with cap := fun t => (h.sell.cap t).trans hw }, h.balanced⟩,b,e,u⟩⟩

theorem Best.profile (hm : Best m) : Profile (X m) (Z m) := by
  have hx : Field 1200 (X m) :=
    ⟨hm.sched.x.meas,fun t => (hm.sched.x.bound t).trans (by norm_num)⟩
  have hz : Field 1200 (Z m) :=
    ⟨hm.sched.z.meas,fun t => (hm.sched.z.bound t).trans (by norm_num)⟩
  obtain ⟨L,hL⟩ := Choice.support hm.sched hm.zero
  refine ⟨hx,hz,fun t ht r => ⟨past (Z m) t+L,future (X m) t,fun c hc hw =>
    mean_mem (hx.ig.mono_set hc) (hz.ig.mono_set hc) ?_⟩⟩
  filter_upwards [ae_mono (Measure.restrict_mono hc (le_refl volume)) hL,ae_restrict_mem c.meas]
    with u hu hcu
  have hb := unit.sub (hc hcu)
  have hd : 3*1200*rad (t-u) ≤ 3600*rad r :=
    by convert mul_le_mul_of_nonneg_left (rad_mono (hw u hcu)) (by norm_num : (0:ℝ) ≤ 3600) using 2;norm_num
  exact mix_mem hu (hm.sched.buy.cap u) (hm.sched.sell.cap u)
    (by rw [add_sub_add_right_eq_sub];exact (pot' hz hb ht).trans hd) ((pot hx hb ht).trans hd)

end Impact.Mesh
