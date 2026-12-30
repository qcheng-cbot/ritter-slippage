import Impact.Clock.Change
/-! The change of time divides each signed rate by the local stretch.
The proportions and both one-sided volumes survive. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Clock
open Strict Relax Choice

def size (d : ℝ) := (Real.sqrt d)⁻¹
theorem size_nn (d : ℝ) : 0 ≤ size d := inv_nonneg.mpr (Real.sqrt_nonneg _)
def retime (m : ℝ → Mix) (c e y : ℝ) : Mix :=
  (m (back c e y)).mul (size (slope c e (back c e y))) (size_nn _)

variable {c e M : ℝ} {m : ℝ → Mix}

theorem at_warp (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) (m : ℝ → Mix) (t : ℝ) :
    retime m c e (warp c e t) = (m t).mul (size (slope c e t)) (size_nn _) := by
  unfold retime
  simp only [back_warp hc he]

theorem products (w : Mix) {d : ℝ} (hd : 0 < d) :
    let v := w.mul (size d) (size_nn _)
    d*v.x = w.x ∧ d*v.z = Real.sqrt d*w.z ∧ d*v.a = w.a*d⁻¹ ∧ d*v.b = w.b := by
  have ht := Real.sq_sqrt hd.le
  have hp := Real.sqrt_pos.mpr hd
  simp only [size,Mix.mul,Side.mul,Mix.x,Mix.z,Mix.a,Mix.b,Side.p,Side.q,Side.e]
  constructor
  · field_simp
    rw [ht]
  constructor
  · field_simp
    rw [ht]
  constructor
  · field_simp
    rw [show Real.sqrt d ^ 4 = d^2 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,ht]]
  · field_simp
    rw [ht]

theorem track {v : ℝ → Side} (h : Lane M v) (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) :
    Lane (2*M) (fun t => (v (back c e t)).mul (size (slope c e (back c e t))) (size_nn _)) := by
  have hm := back_meas c e
  refine ⟨?_,h.measD.comp hm,?_,fun t => h.time _⟩
  · exact (((slope_meas c e).comp hm).sqrt.inv).mul (h.measZ.comp hm)
  intro t
  have hb : 1/2 < slope c e (back c e t) :=
    (mod_bound (centered (front_mem c _) hc) he).1
  have hp : 1/2 ≤ Real.sqrt (slope c e (back c e t)) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hb' : size (slope c e (back c e t)) ≤ 2 := by
    rw [size,← one_div,div_le_iff₀ (slope_pos hc he _ |> Real.sqrt_pos.mpr)]
    linarith
  exact mul_le_mul hb' (h.cap _) (v _).zn (by norm_num)

theorem legal (hm : Schedule M m) (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) :
    Schedule (2*M) (retime m c e) := by
  refine ⟨track hm.buy hc he,track hm.sell hc he,?_⟩
  unfold Cell.mass
  rw [subst hc he,← show (∫ t, X m t ∂μ) = 0 from hm.balanced]
  apply integral_congr_ae
  filter_upwards with t
  rw [X,at_warp hc he]
  exact (products _ (slope_pos hc he _)).1

theorem fees (m : ℝ → Mix) (hc : c ∈ Icc (0:ℝ) 1) (he : |e| < 1/2) :
    B (retime m c e) = B m ∧
    A (retime m c e) = ∫ t, square m t*(slope c e t)⁻¹ ∂μ := by
  constructor
  · unfold B Cell.mass
    rw [subst hc he]
    apply integral_congr_ae
    filter_upwards with t
    rw [volumeRate,at_warp hc he]
    exact (products _ (slope_pos hc he _)).2.2.2
  · unfold A Cell.mass
    rw [subst hc he]
    apply integral_congr_ae
    filter_upwards with t
    rw [square,at_warp hc he]
    exact (products _ (slope_pos hc he _)).2.2.1

end Impact.Clock
