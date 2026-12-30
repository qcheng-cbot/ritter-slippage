import Impact.Relax.Clamp
/-! At every slippage of at least 1/50, the balanced truncation
reduces the cost whenever the original amplitude was calibrated. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Relax
open Strict

variable {v : ℝ → ℝ} {s r t : ℝ}

theorem future_bound (h : Normalized v) (ht : t ∈ unit.dom) :
    |future v t| ≤ (3/2)*Real.sqrt (size v) := by
  have he := cauchy (G_intR unit t) (G2_intR t) h.round.1 (fun _ _ => le_rfl)
  have h0 : 0 ≤ t := ht.1.le
  rw [col2,F2_zero (sub_nonpos.mpr h0),sub_zero,h.scale] at he
  have hm : F2 (1-t) ≤ 2 := (F2_mono (show 1-t ≤ 1 by linarith)).trans_eq (by norm_num [F2])
  have hp := size_nn v
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hp]
  exact he.trans (mul_le_mul_of_nonneg_right (hm.trans (by norm_num)) hp)

theorem cut_size (h : Normalized v) (hr : 0 ≤ r) : size (cut v r) ≤ size v :=
  unit.mass_mono (cut_cont h.round.1 r).abs h.round.1.abs (fun _ _ => clip_abs hr _)

theorem past_cut (h : Normalized v) (hr : 0 ≤ r) (ht : t ∈ unit.dom) :
    |past (fun x => root (cut v r x)) t| ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 2)
  rw [sq_abs]
  exact (past_sq (cut_cont h.round.1 _) ht).trans (by linarith [cut_size h hr,h.le_one])

theorem change_cut (h : Normalized v) (hs : 1/50 ≤ s) (hr : size v/4 ≤ r) (ht : t ∈ unit.dom) :
    changeAt v (cut v r - v) s t ≤ (-5)*(cut v r t - v t) := by
  let a := v t
  let b := clip r a
  have h0 : 0 ≤ r := by linarith [size_nn v]
  obtain ⟨h1,h2,_⟩ := clip_stats h0 a
  have h3 := mul_le_mul_of_nonneg_left (clip_root (size_nn v) h.le_one hr a)
    (show 0 ≤ (3:ℝ)/2 by norm_num)
  have h4 := mul_le_mul_of_nonneg_right hs (show 0 ≤ fee a-fee b by
    change 0 ≤ fee a - fee (clip r a)
    linarith only [h2,loss_abs a])
  have hx : (b-a)*past (fun x => root (cut v r x)) t ≤ 2*|b-a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (past_cut h h0 ht) (abs_nonneg _)
  have hy : (root b-root a)*future v t ≤ 3*|b-a| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (future_bound h ht) (abs_nonneg _)).trans ?_
    unfold b
    linarith only [h3]
  simp only [changeAt,Pi.sub_apply,add_sub_cancel]
  change (b-a)*past (fun x => root (cut v r x)) t + (root b-root a)*future v t +
    s*(fee b-fee a) ≤ (-5)*(b-a)
  change |b-a| + (b-a) = 2*loss a at h1
  change 512*loss a ≤ fee a - fee b at h2
  linarith only [h1,h2,h4,hx,hy,loss_abs a]

theorem value_cut (h : Normalized v) (hs : 1/50 ≤ s) (hr : size v/4 ≤ r)
    (he : unit.mass (cut v r) = 0) :
    value (cut v r) s ≤ value v s := by
  have hv := h.round.1
  have hw := cut_cont hv r
  obtain ⟨hi,hh⟩ := change hv (show Continuous (cut v r - v) from hw.sub hv) s
  have hm := setIntegral_mono_on hi (unit.intg
    (show Continuous (fun t => -5*(cut v r t - v t)) by fun_prop)) unit.meas
    (fun _ ht => change_cut h hs hr ht)
  rw [add_sub_cancel] at hh
  apply sub_nonpos.mp
  rw [hh]
  exact hm.trans_eq (show unit.mass (fun t => -5*(cut v r t - v t)) = 0 by
    rw [unit.mass_mul,unit.mass_sub hw hv,he,h.round.2];ring)

theorem size_kept (h : Normalized v) (hr : 0 ≤ r) (he : unit.mass (cut v r) = 0) :
    size v/2 ≤ size (cut v r) := by
  have hv := h.round.1
  have hw := cut_cont hv r
  have hi := unit.mass_mono (f:=fun t => |v t|+(cut v r t-v t))
    (g:=fun t => |cut v r t|+2*loss (v t)) (by fun_prop) (by fun_prop) (by
      intro t _
      have hm := (clip_stats hr (v t)).1
      have hl := abs_sub_abs_le_abs_sub (v t) (clip r (v t))
      rw [abs_sub_comm (v t)] at hl
      unfold cut
      linarith only [hl,hm])
  rw [unit.mass_add hv.abs (by fun_prop),unit.mass_add hw.abs (by fun_prop),
    unit.mass_sub hw hv,unit.mass_mul,he,h.round.2] at hi
  have ht := tail_bound h
  have hs := size_nn v
  unfold size at *
  linarith only [hi,ht,hs]

theorem expense_cut (h : Normalized v) (hr : 0 ≤ r) : expense (cut v r) ≤ 2 := by
  have hh := unit.mass_mono (f:=fun t => cut v r t ^ 2) (g:=fun t => v t ^ 2)
    ((cut_cont h.round.1 _).pow 2) (h.round.1.pow 2) (fun _ _ => sq_le_sq.mpr (clip_abs hr _))
  change energy (cut v r) ≤ energy v at hh
  change energy (cut v r) + size (cut v r) ≤ 2
  linarith only [hh,h.scale,h.le_one,cut_size h hr]

theorem reflect (v : ℝ → ℝ) : unit.mass (cut (-v) 512) = -unit.mass (cut v 512) := by
  have he : cut (-v) 512 = -cut v 512 := by
    ext t
    simp only [cut,clip,Pi.neg_apply]
    rcases le_total (v t) (-512) with h|h
    · rw [min_eq_left (by linarith : (512:ℝ) ≤ -v t),max_eq_right (by norm_num : (-512:ℝ) ≤ 512),
        min_eq_right (by linarith : v t ≤ 512),max_eq_left h];ring
    rcases le_total (v t) 512 with e|e
    · rw [min_eq_right (by linarith : -v t ≤ 512),max_eq_right (by linarith : -512 ≤ -v t),
        min_eq_right e,max_eq_right h]
    · rw [min_eq_right (by linarith : -v t ≤ 512),max_eq_left (by linarith : -v t ≤ -512),
        min_eq_left e,max_eq_right (by norm_num : (-512:ℝ) ≤ 512)]
  simp only [he,Cell.mass,Pi.neg_apply,integral_neg]

structure Limited (u : ℝ → ℝ) : Prop where
  round : Round u
  cap : ∀ t, |u t| ≤ 512
  low : 1/4000 ≤ size u
  high : expense u ≤ 2

theorem truncate (h : Normalized v) (hs : 1/50 ≤ s) (he : value v s < 0) :
    ∃ w, Limited w ∧ value w s < 0 := by
  suffices aux : ∀ u, Normalized u → 0 ≤ unit.mass (cut u 512) → value u s < 0 →
      ∃ w, Limited w ∧ value w s < 0 by
    rcases le_total 0 (unit.mass (cut v 512)) with h0|h0
    · exact aux v h h0 he
    · exact aux (-v) h.neg (by rw [reflect];linarith) (by rwa [neg_value])
  intro u hu hi hv
  have hm : 1/2000 < size u := by
    by_contra! h0
    have he' : impact u + s*(energy u + size u) < 0 := hv
    linarith only [small_size hu.round.1 h0,he',hu.scale,mul_le_mul_of_nonneg_right hs (size_nn u),
      congrArg (s*·) hu.scale]
  obtain ⟨r,hr,hh⟩ := find_cut hu hi
  have hr0 : 0 ≤ r := by linarith [hr.1]
  exact ⟨cut u r,⟨⟨cut_cont hu.round.1 r,hh⟩,fun _ => clip_limit hr.2 _,
    by linarith only [hm,size_kept hu hr0 hh],expense_cut hu hr0⟩,(value_cut hu hs hr.1 hh).trans_lt hv⟩

end Impact.Relax
