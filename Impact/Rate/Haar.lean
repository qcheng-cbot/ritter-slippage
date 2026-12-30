import Impact.Rate.Square
/-! An exact identity for two adjacent averages, then a coercive
bound on the loss across one doubling of scale. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rate
open Moving Choice Relax

variable {a b h : ℝ} {f : ℝ → ℝ}

def dyad (f : ℝ → ℝ) (h : ℝ) := Moving.sq (avg f h) / h
def dropAt (f : ℝ → ℝ) (h : ℝ) := dyad f h - 2*dyad f (2*h)

theorem average_ig (hf : Held f) (hh : 0 ≤ h) : Integrable (fun t => avg f h t ^ 2) := by
  simp only [avg,div_pow]
  exact (hf.box_ig hh).div_const _

theorem haar_exact (hf : Held f) (hh : 0 < h) (hd : Held (diff f h)) :
    4*Moving.sq (avg f (2*h)) + Moving.sq (avg (diff f h) h) =
      4*Moving.sq (avg f h) := by
  have h0 := average_ig hf hh.le
  have h1 := average_ig hf (show 0 ≤ 2*h by positivity)
  have h2 := average_ig hd hh.le
  have he : 4*Moving.sq (avg f h) =
      (∫ t, 2*avg f h t ^ 2 + 2*avg f h (t+h) ^ 2) := by
    rw [integral_add (h0.const_mul _) ((h0.comp_add_right h).const_mul _),
      integral_const_mul,integral_const_mul,integral_add_right_eq_self (fun t => avg f h t^2) h,
      Moving.sq]
    ring
  rw [he,Moving.sq,Moving.sq,←integral_const_mul,←integral_add (h1.const_mul _) h2]
  apply integral_congr_ae
  filter_upwards with t
  rw [hf.commute hh]
  have ht := hf.box_add hh.le hh.le t
  unfold avg
  rw [two_mul,ht]
  field_simp
  ring

theorem dyad_bound (hf : Held f) (hh : 0 < h) :
    dyad f h ≤ 13 * exponent h * Moving.energy f := by
  have hm : exponent h = h^(9/4:ℝ)/h^4 := by
    rw [exponent,show (-7/4:ℝ)=9/4-((4:ℕ):ℝ) by norm_num,
      Real.rpow_sub hh, Real.rpow_natCast]
  have hl := hf.single hh
  simp only [dyad,Moving.sq,avg,div_pow,integral_div,hm]
  unfold Moving.sq at hl
  field_simp
  linarith only [hl]

theorem loss (hf : Held f) (hh : 0 < h) (hd : Held (diff f h)) :
    4 * dropAt f h ≤ 13 * densityE f h := by
  have he : 4 * dropAt f h = dyad (diff f h) h := by
    unfold dropAt dyad
    field_simp
    rw [mul_comm h 2]
    linarith only [haar_exact hf hh hd]
  rw [he,densityE,←mul_assoc 13]
  exact dyad_bound hd hh

end Impact.Rate

