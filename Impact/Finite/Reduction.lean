import Impact.Finite.Tail
/-! Balanced clipping reduces cost at and above the cutoff. This transfers
strict positivity to all normalized finite-energy functions. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.FiniteRate
open Strict Relax

namespace Scaled
variable {v : ℝ → ℝ} {r t s : ℝ}

theorem kept (h : Scaled v) (hr : 0 ≤ r) (hu : r ≤ 512)
    (he : unit.mass (cut v r) = 0) : size v/2 ≤ size (cut v r) := by
  have hi := integr h.sq
  have hj := (within h.meas hu).ig
  have hk : Integrable (fun t => cut v r t - v t) μ := hj.sub hi
  have hh : unit.mass (fun t => |v t| + (cut v r t - v t)) ≤
      unit.mass (fun t => |cut v r t| + 2*loss (v t)) := by
    apply integral_mono (hi.abs.add hk) (hj.abs.add (h.tail_ig.const_mul _))
    intro t
    have hm := (clip_stats hr (v t)).1
    have ht := abs_sub_abs_le_abs_sub (v t) (clip r (v t))
    rw [abs_sub_comm (v t) (clip _ _)] at ht
    simp only [Relax.cut,Pi.add_apply]
    linarith only [hm,ht]
  rw [add_mass hi.abs hk,add_mass hj.abs (h.tail_ig.const_mul _),sub_mass hj hi,Cell.mass_mul,
    he,h.bal] at hh
  have ht := h.tail
  have hs := size_nn v
  unfold size at *
  linarith only [hh,ht,hs]

theorem back (h : Scaled v) (ht : t ∈ unit.dom) :
    |future v t| ≤ (3/2)*Real.sqrt (size v) := by
  have he := future_bound_sq h.sq ht
  have hp := size_nn v
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hp]
  linarith only [he,h.eq,hp]

theorem front (h : Scaled v) (hr : 0 ≤ r) (hu : r ≤ 512) (ht : t ∈ unit.dom) :
    |past (fun u => root (cut v r u)) t| ≤ 2 := by
  have hi : size (cut v r) ≤ size v :=
    integral_mono (within h.meas hu).ig.abs (integr h.sq).abs (fun u => clip_abs hr (v u))
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 2)
  rw [sq_abs]
  exact (past_bound_sq (cap h.meas hu) ht).trans (by linarith [h.le_one])

theorem compare (h : Scaled v) (hs : 1/50 ≤ s) (hr : size v/4 ≤ r) (hu : r ≤ 512)
    (ht : t ∈ unit.dom) :
    bill v (cut v r) s t ≤ (-5)*(cut v r t - v t) := by
  let a := v t
  let b := clip r a
  have h0 : 0 ≤ r := by linarith [size_nn v]
  obtain ⟨h1,h2,_⟩ := clip_stats h0 a
  have h3 := mul_le_mul_of_nonneg_left (clip_root (size_nn v) h.le_one hr a)
    (show 0 ≤ (3:ℝ)/2 by norm_num)
  have h4 := mul_le_mul_of_nonneg_right hs (show 0 ≤ fee a-fee b by
    change 0 ≤ fee a-fee (clip r a)
    linarith only [h2,loss_abs a])
  have hx : (b-a)*past (fun u => root (cut v r u)) t ≤ 2*|b-a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.front h0 hu ht) (abs_nonneg _)
  have hy : (root b-root a)*future v t ≤ 3*|b-a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (h.back ht) (abs_nonneg _)).trans ?_
    unfold b
    linarith only [h3]
  change (b-a)*past (fun u => root (cut v r u)) t + (root b-root a)*future v t +
    s*(fee b-fee a) ≤ (-5)*(b-a)
  change |b-a| + (b-a) = 2*loss a at h1
  change 512*loss a ≤ fee a-fee b at h2
  linarith only [h1,h2,h4,hx,hy,loss_abs a]

theorem cheaper (h : Scaled v) (hs : 1/50 ≤ s) (hr : size v/4 ≤ r) (hu : r ≤ 512)
    (he : unit.mass (cut v r) = 0) :
    value (cut v r) s ≤ value v s := by
  obtain ⟨hi,hh⟩ := difference h.sq (cap h.meas hu) s
  have hj := (within h.meas hu).ig
  have hk := integr h.sq
  have hm := setIntegral_mono_on hi ((hj.sub hk).const_mul (-5)) unit.meas
    (fun _ ht => h.compare hs hr hu ht)
  apply sub_nonpos.mp
  rw [hh]
  exact hm.trans_eq (show unit.mass (fun t => -5*(cut v r t-v t)) = 0 by
    rw [Cell.mass_mul,sub_mass hj hk,he,h.bal];ring)

theorem oriented (h : Scaled v) (hn : 0 < size v) (he : 0 ≤ unit.mass (cut v 512)) :
    0 < value v threshold := by
  obtain ⟨r,hr,hb⟩ := h.balance he
  have ht := h.kept (by linarith [hr.1]) hr.2 hb
  have hp := Choice.ordinary_strict (within h.meas hr.2) hb ((half_pos hn).trans_le ht)
  exact hp.trans_le (h.cheaper (by linarith [Witness.lower]) hr.1 hr.2 hb)

theorem positive (h : Scaled v) (hn : 0 < size v) :
    0 < value v threshold := by
  rcases le_total 0 (unit.mass (cut v 512)) with he|he
  · exact h.oriented hn he
  rw [←neg_value]
  apply h.neg.oriented
  · simpa only [size,Pi.neg_apply,abs_neg] using hn
  rw [Relax.reflect];exact neg_nonneg.mpr he

end Scaled
end Impact.FiniteRate
