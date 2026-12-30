import Impact.Mesh.TV
/-! A uniform modulus with respect to the origin of a lattice. -/
noncomputable section
namespace Impact.Mesh
open Relax Phase
variable {x z : ℝ → ℝ} {a h : ℝ} {n : ℕ}

private theorem compare {R U V W : ℤ → ℝ} {M : ℝ}
    (hu : Short U) (hv : Short V) (hw : Short W)
    (hb : ∀ j, |U j| ≤ M) (hc : ∀ j, |V j| ≤ M)
    (he : ∀ j, R j = W j + (U j - U (j+1)) + (V j - V (j-1))) :
    |(∑' j, weight j*R j) - ∑' j, weight j*W j| ≤ 12*M := by
  have hp : ∀ j, weight j*R j = weight j*W j +
        (weight j*U j - weight j*U (j+1)) + (weight j*V j - weight j*V (j+(-1))) := by
    intro j
    rw [he,← sub_eq_add_neg]
    ring
  have ha := (hu.left weight).sum.sub ((hu.shift 1).left weight).sum
  have hd := (hv.left weight).sum.sub ((hv.shift (-1)).left weight).sum
  simp_rw [hp]
  rw [((hw.left weight).sum.add ha).tsum_add hd,(hw.left weight).sum.tsum_add ha]
  have hh := abs_le.mp (delta_front hu hb)
  have hg := abs_le.mp (delta_back hv hc)
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,hg.1,hg.2]

theorem Profile.shift (p : Profile x z) (hn : Step n h) (ha : 0 ≤ a) (hb : a ≤ h) :
    |project x z h a - project x z h 0| ≤ scale*(a/h)*rad h := by
  let u := flux x h a
  let v := flux z h a
  let y := sample x h 0
  let w := sample z h 0
  let Y := sample x h a
  let W := sample z h a
  have hu : Packed n u := flux_packed x hn ha hb
  have hv : Packed n v := flux_packed z hn ha hb
  have hy : Packed n y := sample_packed x hn le_rfl hn.pos.le
  have hw : Packed n w := sample_packed z hn le_rfl hn.pos.le
  have hb' : Packed n W := sample_packed z hn ha hb
  have hU : ∀ j, |corr h u W j| ≤ 3000000*(a/h) := fun j => by
    have hg := corr_box hn hb' (flux_bound p.left hn.pos ha)
      (sample_bound p.right hn.pos a) j
    linarith only [hg,div_nonneg ha hn.pos.le]
  have hV : ∀ j, |corr h y v j| ≤ 3000000*(a/h) := fun j => by
    have hg := corr_box hn hv (sample_bound p.left hn.pos 0)
      (flux_bound p.right hn.pos ha) j
    linarith only [hg,div_nonneg ha hn.pos.le]
  have eY : Y = fun i => y i+u i-u (i+1) := funext (sample_flux x h a)
  have eW : W = fun i => w i+v i-v (i+1) := funext (sample_flux z h a)
  have hg := compare (R:=corr h Y W) (hu.short.corr hb'.short h) (hy.short.corr hv.short h)
    (hy.short.corr hw.short h) hU hV (fun j => by
      rw [eY,eW,corr_split hu.short hv.short hw.short])
  unfold project bill
  rw [←mul_sub,abs_mul,abs_of_nonneg (rad_nn h)]
  apply (mul_le_mul_of_nonneg_left hg (rad_nn h)).trans
  unfold scale
  linarith only [mul_nonneg (div_nonneg ha hn.pos.le) (rad_nn h)]

end Impact.Mesh
