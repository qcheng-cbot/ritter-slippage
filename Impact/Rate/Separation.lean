import Impact.Rate.Loss
/-! An L² separation between long averages that cancel and short
averages that cannot cancel because the number of cuts is bounded. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

def level (I : Cell) (m : ℝ) := (m^2/8)*I.len

variable {M : ℕ} {v : ℝ → ℝ} {r t m : ℝ} {I : Cell}

theorem clipped_held (hv : Nice v) (hi : I.dom ⊆ unit.dom) : Held (clipTo I v) :=
  ⟨hv.ind I.meas,fun _ ht => indicator_of_notMem (fun h => ht (hi h)) _⟩

theorem outside_avg (v : ℝ → ℝ) (ht : t ∉ Icc (I.b-(I.len+r)) I.b) :
    avg (clipTo I v) r t = 0 := by
  rw [avg,box]
  have he : (∫ y in Ioc t (t+r), clipTo I v y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    apply indicator_of_notMem
    intro h
    exact ht ⟨by unfold Cell.len;linarith [hy.2,h.1],hy.1.le.trans h.2⟩
  rw [he,zero_div]

theorem level_pos (I : Cell) (hm : 0 < m) : 0 < level I m :=
  mul_pos (by positivity) I.pos

theorem short_lower (hv : Relax.Field 512 v) (hB : Bins.Blocks v M)
    (hi : I.dom ⊆ unit.dom) (hm : 0 < m) (hv' : m*I.len ≤ I.mass (mag v))
    (hr : 0 < r) (hr' : r ≤ I.len) (hs : 1024*(M*r) ≤ m*I.len) :
    level I m ≤ Moving.sq (avg (clipTo I v) r) := by
  have hq := lost_le hv hB hi hr
  have ht : m*I.len/2 ≤ ∫ t, |avg (clipTo I v) r t| := by linarith only [hv',hs,hq]
  have hh := clipped_held (show Nice v from ⟨_,hv⟩) hi
  have h1 := average_ig hh hr.le
  have h2 := strip_ig I.b (I.len+r)
  have hh' : 2*(m/4)*(∫ t, |avg (clipTo I v) r t|) ≤
      Moving.sq (avg (clipTo I v) r) + (m/4)^2*(I.len+r) := by
    have he := strip_total I.b (add_nonneg I.pos.le hr.le)
    rw [←he,Moving.sq,←integral_const_mul,←integral_const_mul,
      ←integral_add h1 (h2.const_mul _)]
    apply integral_mono ((avg_ig hh hr).abs.const_mul _) (h1.add (h2.const_mul _))
    intro t
    simp only [Pi.add_apply]
    by_cases h : t ∈ Icc (I.b-(I.len+r)) I.b
    · rw [stripAt,indicator_of_mem h]
      linarith only [sq_nonneg (|avg (clipTo I v) r t|-m/4),sq_abs (avg (clipTo I v) r t)]
    simp only [outside_avg v h,stripAt,indicator_of_notMem h]
    norm_num
  unfold level
  linarith only [hh',mul_le_mul_of_nonneg_left ht hm.le,
    mul_le_mul_of_nonneg_left hr' (sq_nonneg m)]

theorem long_upper (hv : Nice v) (hi : I.dom ⊆ unit.dom)
    (hr : 0 < r) (hr' : r ≤ I.len) (hu : ∀ t, |avg (clipTo I v) r t| ≤ m/8) :
    Moving.sq (avg (clipTo I v) r) ≤ level I m/4 := by
  have hh := clipped_held hv hi
  have ht := strip_ig I.b (I.len+r)
  trans (m/8)^2*(∫ t, stripAt I.b (I.len+r) t)
  · rw [Moving.sq,←integral_const_mul]
    apply integral_mono (average_ig hh hr.le) (ht.const_mul _)
    intro t
    dsimp only
    by_cases h : t ∈ Icc (I.b-(I.len+r)) I.b
    · rw [stripAt,indicator_of_mem h,mul_one,←sq_abs (avg _ _ _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu t) _
    rw [outside_avg v h,stripAt,indicator_of_notMem h]
    norm_num
  rw [strip_total _ (add_nonneg I.pos.le hr.le),level]
  linarith only [mul_le_mul_of_nonneg_left hr' (sq_nonneg m)]

end Impact.Rate

