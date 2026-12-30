import Impact.Gap.Powers
/-! Four homogeneous polynomials of degree 8, one on each pair of quadrants. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
set_option maxHeartbeats 1400000
private theorem plus {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ eps*x^8 - 2*y^4*x^4 + y^8 + gamma*y^3*x^5 := by
  unfold eps gamma
  rcases le_total (12200/10000*y) x with h|h
  · obtain ⟨t,ht,e⟩ := exists_nonneg_add_of_le h
    rw [← e]
    ring_nf
    positivity
  · have h' : 10000/12200*x ≤ y := by linarith
    obtain ⟨t,ht,e⟩ := exists_nonneg_add_of_le h'
    rw [← e]
    ring_nf
    positivity

private theorem minus {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ eps*x^8 + 2*y^4*x^4 + y^8 - gamma*y^3*x^5 := by
  unfold eps gamma
  rcases le_total (21000/10000*y) x with h|h
  · obtain ⟨t,ht,e⟩ := exists_nonneg_add_of_le h
    rw [← e]
    ring_nf
    positivity
  · have h' : 10000/21000*x ≤ y := by linarith
    obtain ⟨t,ht,e⟩ := exists_nonneg_add_of_le h'
    rw [← e]
    ring_nf
    positivity

private theorem opposite {y x : ℝ} (hx : 0 ≤ y) (hy : 0 ≤ x) :
    0 ≤ (105/4-d)*y^8 - 2*d*x^4*y^4 + 70*x^5*y^3 + (175/4-d)*x^8 := by
  unfold d
  rcases le_total (1845592/1000000*x) y with h|h
  · obtain ⟨t,ht,e⟩ := exists_nonneg_add_of_le h
    rw [← e]
    ring_nf
    positivity
  · have h' : 1000000/1845592*y ≤ x := by linarith
    obtain ⟨t,ht,e⟩ := exists_nonneg_add_of_le h'
    rw [← e]
    ring_nf
    positivity

private theorem same {y x : ℝ} (hx : 0 ≤ y) (hy : 0 ≤ x) :
    0 ≤ (105/4-d)*y^8 + 2*d*x^4*y^4 - 70*x^5*y^3 + (175/4-d)*x^8 := by
  unfold d
  rcases le_total (1/1*x) y with h|h
  · obtain ⟨t,ht,e⟩ := exists_nonneg_add_of_le h
    rw [← e]
    ring_nf
    positivity
  · have h' : 1/1*y ≤ x := by linarith
    obtain ⟨t,ht,e⟩ := exists_nonneg_add_of_le h'
    rw [← e]
    ring_nf
    positivity

theorem mean_point (x b : ℝ) :
    2*eta b*eta x-(eta b)^2 ≤ eps*(eta x)^2 + gamma*b^3*x^5 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 b with hb|hb
  · rw [eta_pos hx,eta_pos hb]
    linarith only [plus hx hb]
  · rw [eta_pos hx,eta_neg hb]
    linarith only [minus hx (neg_nonneg.mpr hb)]
  · rw [eta_neg hx,eta_pos hb]
    linarith only [minus (neg_nonneg.mpr hx) hb]
  · rw [eta_neg hx,eta_neg hb]
    linarith only [plus (neg_nonneg.mpr hx) (neg_nonneg.mpr hb)]

theorem excess (x y : ℝ) :
    d*(eta x-eta y)^2 ≤ 105/4*(eta y)^2 - 70*x^5*y^3 + 175/4*(eta x)^2 := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [eta_pos hx,eta_pos hy]
    linarith only [same hy hx]
  · rw [eta_pos hx,eta_neg hy]
    linarith only [opposite (neg_nonneg.mpr hy) hx]
  · rw [eta_neg hx,eta_pos hy]
    linarith only [opposite hy (neg_nonneg.mpr hx)]
  · rw [eta_neg hx,eta_neg hy]
    linarith only [same (neg_nonneg.mpr hy) (neg_nonneg.mpr hx)]

end Impact.Gap
