import Impact.Relax.NoGap
import Impact.Relax.Limits
import Impact.Relax.Sequence
/-!
An optimal, nonzero, bounded schedule of mixtures. The rate bound is
in the original speed units. Taking the limit of the quadratic cost
never requires an unjustified weak-continuity assumption.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax
open Strict

def capRoot := Real.sqrt 512

theorem capRoot_nn : 0 ≤ capRoot := Real.sqrt_nonneg _

structure Cluster (v : ℕ → ℝ → ℝ) (m : ℝ → Mix) (E : ℝ → ℝ) : Prop where
  legal : Schedule capRoot m
  rate : Trace v (X m)
  signal : Trace (fun n t => root (v n t)) (Z m)
  size : Trace (fun n t => |v n t|) (volumeRate m)
  squareCost : Trace (fun n t => v n t^2) E
  lower : square m ≤ᵐ[μ] E
  buyRoot : Trace (fun n t => Real.sqrt (v n t)) (fun t => (m t).buy.q)
  buyVol : Trace (fun n t => (Real.sqrt (v n t))^2) (fun t => (m t).buy.p)
  sellRoot : Trace (fun n t => Real.sqrt (-(v n t))) (fun t => (m t).sell.q)
  sellVol : Trace (fun n t => (Real.sqrt (-(v n t)))^2) (fun t => (m t).sell.p)

theorem signs (u : ℝ) :
    Real.sqrt u^2 - Real.sqrt (-u)^2 = u ∧
    Real.sqrt u^2 + Real.sqrt (-u)^2 = |u| ∧
    Real.sqrt u^4 + Real.sqrt (-u)^4 = u^2 := by
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,pow_mul]
  rcases le_total 0 u with h|h
  · rw [Real.sq_sqrt h,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h),abs_of_nonneg h]
    simp
  · rw [Real.sq_sqrt (neg_nonneg.mpr h),Real.sqrt_eq_zero_of_nonpos h,abs_of_nonpos h]
    simp

theorem cluster_fields {v : ℕ → ℝ → ℝ} (h : ∀ n, Field 512 (v n))
    (hbal : ∀ n, unit.mass (v n) = 0) :
    ∃ m E, Cluster v m E := by
  let x := fun n t => Real.sqrt (v n t)
  let y := fun n t => Real.sqrt (-(v n t))
  have hx (n : ℕ) : Measurable (x n) := Real.continuous_sqrt.measurable.comp (h n).meas
  have hy (n : ℕ) : Measurable (y n) := Real.continuous_sqrt.measurable.comp (h n).meas.neg
  have xn (n : ℕ) (t : ℝ) : 0 ≤ x n t := Real.sqrt_nonneg _
  have yn (n : ℕ) (t : ℝ) : 0 ≤ y n t := Real.sqrt_nonneg _
  have xb (n : ℕ) (t : ℝ) : x n t ≤ capRoot :=
    Real.sqrt_le_sqrt ((le_abs_self _).trans ((h n).bound t))
  have yb (n : ℕ) (t : ℝ) : y n t ≤ capRoot :=
    Real.sqrt_le_sqrt ((neg_le_abs _).trans ((h n).bound t))
  obtain ⟨q,p,e,hx'⟩ := summarize hx (fun n t => (abs_of_nonneg (xn n t)).trans_le (xb n t))
  obtain ⟨r,b,g,hy'⟩ := summarize hy (fun n t => (abs_of_nonneg (yn n t)).trans_le (yb n t))
  have ht := hx'.budget hy' (by
    intro n t
    unfold x y
    rcases le_total 0 (v n t) with h0|h0
    · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h0),mul_zero]
    · rw [Real.sqrt_eq_zero_of_nonpos h0,zero_mul])
  have he : ∀ᵐ t ∂μ, Both capRoot 1 (q t) (p t) (e t) (r t) (b t) (g t) := by
    filter_upwards [hx'.hull xn xb,hy'.hull yn yb,ht] with t a c he
    exact ⟨zero_lt_one,a,c,he⟩
  obtain ⟨m,buy,sell,hp,hq,hb,hg,hx1,hx2,hy1,hy2⟩ := realize capRoot_nn hx' hy' he
  have ex : (fun n t => x n t^2-y n t^2) = v := by ext n t; exact (signs _).1
  have ea : (fun n t => x n t^4+y n t^4) = fun n t => v n t^2 := by ext n t;exact (signs _).2.2
  have eb : (fun n t => x n t^2+y n t^2) = fun n t => |v n t| := by ext n t;exact (signs _).2.1
  have ha := hx'.fourth.add hy'.fourth
  have hr := (hx'.second.sub hy'.second).replace hp (buy.p.sub sell.p).meas
  have hz := (hx'.first.sub hy'.first).replace hq (buy.q.sub sell.q).meas
  have hl := (hx'.second.add hy'.second).replace hb (buy.p.add sell.p).meas
  rw [ex] at hr
  rw [ea] at ha
  rw [eb] at hl
  have hzero : unit.mass (X m) = 0 := tendsto_nhds_unique (hr.mass (c:=unit) Subset.rfl)
    (tendsto_const_nhds.congr (fun n => (hbal n).symm))
  exact ⟨m,_,⟨buy,sell,hzero⟩,hr,hz,hl,ha,hg,
    hx'.first.replace hx1 buy.q.meas,hx'.second.replace hx2 buy.p.meas,
    hy'.first.replace hy1 sell.q.meas,hy'.second.replace hy2 sell.p.meas⟩

theorem cluster {v : ℕ → ℝ → ℝ} (h : ∀ n, Limited (v n)) :
    ∃ m E, Cluster v m E :=
  cluster_fields (fun n => ⟨(h n).round.1.measurable,(h n).cap⟩) (fun n => (h n).round.2)

theorem attained :
    ∃ m, Schedule (Real.sqrt 512) m ∧ 1/4000 ≤ B m ∧ A m = B m ∧
      I m + threshold*(A m+B m) = 0 := by
  obtain ⟨v,hv,hlim⟩ := minimizing
  obtain ⟨m,E,h⟩ := cluster hv
  have hB := h.size.mass (c:=unit) Subset.rfl
  have hb : 1/4000 ≤ B m := ge_of_tendsto' hB (fun n => (hv n).low)
  have hx (n : ℕ) : Field 512 (v n) := ⟨(hv n).round.1.measurable,(hv n).cap⟩
  have hz (n : ℕ) : Field capRoot (fun t => root (v n t)) := by
    refine ⟨(root_cont.comp (hv n).round.1).measurable,fun t => ?_⟩
    rw [← Real.sqrt_sq_eq_abs,root_sq]
    exact Real.sqrt_le_sqrt ((hv n).cap t)
  have hi := h.rate.product h.signal h.legal.x h.legal.z hx hz
  have ha := h.squareCost.mass (c:=unit) Subset.rfl
  have he : I m + threshold*(unit.mass E + B m) = 0 :=
    tendsto_nhds_unique (hi.add ((ha.add hB).const_mul threshold))
      (hlim.mono_left (Ultrafilter.of_le _))
  have hc : A m ≤ unit.mass E := integral_mono_ae h.legal.a.ig h.squareCost.ig h.lower
  have hu : I m + threshold*(A m + B m) ≤ 0 := by
    linarith only [he,mul_le_mul_of_nonneg_left hc threshold_nn]
  exact ⟨m,h.legal,hb,h.legal.optimal_scale (by linarith) hu,hu.antisymm h.legal.safe⟩

end Impact.Relax
