import Impact.Mesh.Triangle
/-! The estimate on oriented triangles passes to general cell averages.
It also controls the adverse sign of the symmetric term. -/
noncomputable section
namespace Impact.Mesh
open Choice
variable {a b x z y w u v p q δ : ℝ}

def Hull (p q δ x z : ℝ) : Prop :=
  ∀ A B C : ℝ, (∀ r, Active p q δ r → A*billRate r + B*r ≤ C) → A*x+B*z ≤ C

theorem Active.mem (ha : Active p q δ a) : Hull p q δ (billRate a) a :=
  fun _ _ _ h => h a ha

theorem turn_cycle : turn x z y w u v = turn y w u v x z := by unfold turn; ring

theorem Hull.corner (hu : Hull p q δ u v)
    (h : ∀ r, Active p q δ r → |turn x z y w (billRate r) r| ≤ 60000*δ) :
    |turn x z y w u v| ≤ 60000*δ := by
  unfold turn at *
  apply abs_le.mpr
  constructor
  · have H := hu (z-w) (y-x) (60000*δ+(z-w)*y-(x-y)*w)
      (fun r hr => by linarith only [(abs_le.mp (h r hr)).1])
    linarith only [H]
  · have H := hu (w-z) (x-y) (60000*δ-(z-w)*y+(x-y)*w)
      (fun r hr => by linarith only [(abs_le.mp (h r hr)).2])
    linarith only [H]

theorem Hull.triangle (hx : Hull p q δ x z) (hy : Hull p q δ y w) (hu : Hull p q δ u v) :
    |turn x z y w u v| ≤ 60000*δ := by
  refine hu.corner (fun r hr => ?_)
  rw [turn_cycle]
  refine hx.corner (fun s hs => ?_)
  rw [turn_cycle]
  refine hy.corner (fun a ha => ?_)
  exact area_all hr hs ha

theorem bill_mono : Monotone billRate := by
  intro a b h
  unfold billRate
  rcases le_total b 0 with hb|hb
  · rw [abs_of_nonpos hb,abs_of_nonpos (h.trans hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ -a-b by linarith)]
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg hb,abs_of_nonneg ha]
    exact mul_le_mul h h ha hb
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (abs_nonneg _)).trans
      (mul_nonneg hb (abs_nonneg _))

theorem Hull.opposite (hx : Hull p q δ x z) (hy : Hull p q δ y w)
    (hxy : y ≤ x) (hzw : z ≤ w) (hd : 0 ≤ δ) :
    (x-y)*(w-z) ≤ 120000*δ := by
  have gh (r s : ℝ) (hr : Active p q δ r) (hs : Active p q δ s) :
      (x-y)*r - (x-y)*s ≤ 120000*δ := by
    rcases le_total r s with h|h
    · linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hxy),hd]
    · have e := (abs_le.mp (hx.triangle hy hr.mem)).2
      have f := (abs_le.mp (hx.triangle hy hs.mem)).1
      unfold turn at e f
      linarith only [e,f,mul_nonneg (sub_nonneg.mpr hzw) (sub_nonneg.mpr (bill_mono h))]
  have hi (r : ℝ) (hr : Active p q δ r) : 0*billRate r + (x-y)*r ≤ 120000*δ+(x-y)*z := by
    have h := hx 0 (y-x) (120000*δ-(x-y)*r) (fun s hs => by linarith only [gh r s hr hs])
    linarith only [h]
  linarith only [hy 0 (x-y) _ hi]

theorem Hull.chord (hx : Hull p q δ x z) (hy : Hull p q δ y w) (hd : 0 ≤ δ) :
    -(120000*δ) ≤ (x-y)*(z-w) := by
  rcases le_total y x with h|h <;> rcases le_total w z with k|k
  · exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k))
  · linarith only [hx.opposite hy h k hd]
  · linarith only [hy.opposite hx h k hd]
  · exact (neg_nonpos.mpr (by positivity)).trans
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr k))

end Impact.Mesh
