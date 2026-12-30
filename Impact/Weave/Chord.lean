import Impact.Mesh.Hull
/-! A coercive chord estimate for mixtures of near-optimal speeds. -/
noncomputable section
namespace Impact.Weave
open Choice Mesh
variable {x z y w p q δ a b A B C : ℝ}

theorem hull_delta (hx : Hull p q δ x z) (hy : Hull p q δ y w)
    (h : ∀ r s, Active p q δ r → Active p q δ s →
      A*(billRate r - billRate s)+B*(r-s) ≤ C) : A*(x-y)+B*(z-w) ≤ C := by
  have hi (r : ℝ) (hr : Active p q δ r) :
      A*billRate r+B*r ≤ C+A*y+B*w := by
    have hu := hy (-A) (-B) (C-A*billRate r-B*r)
      (fun s hs => by linarith only [h r s hr hs])
    linarith only [hu]
  linarith only [hx A B _ hi]

theorem hull_out (hx : Hull p q δ x z) (hy : Hull p q δ y w)
    (h : C < |A*(x-y)+B*(z-w)|) :
    ∃ r s, Active p q δ r ∧ Active p q δ s ∧
      C < |A*(billRate r - billRate s)+B*(r-s)| := by
  by_contra! hu
  apply h.not_ge
  refine abs_le.mpr ⟨?_, hull_delta hx hy fun r s hr hs => (abs_le.mp (hu r s hr hs)).2⟩
  have hv := hull_delta (A:=A) (B:=B) hy hx fun r s hr hs => (abs_le.mp (hu r s hr hs)).2
  linarith only [hv]

theorem bill_metric (ha : |a| ≤ 24) (hb : |b| ≤ 24) :
    |billRate a - billRate b| ≤ 48*|a-b| ∧
    |a-b|^2 ≤ 2*|billRate a - billRate b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm,abs_sub_comm a]
    exact this hb ha (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr (bill_mono h))]
  unfold billRate
  rcases le_total a 0 with hp|hp
  · rw [abs_of_nonpos hp,abs_of_nonpos (h.trans hp)]
    have he : -a-b ≤ 48 := by linarith only [(abs_le.mp ha).1,(abs_le.mp hb).1]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ -3*a-b by linarith only [hp,h])]
  rcases le_total 0 b with hn|hn
  · rw [abs_of_nonneg hp,abs_of_nonneg hn]
    have he : a+b ≤ 48 := by linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+3*b by linarith only [hp,hn])]
  · rw [abs_of_nonneg hp,abs_of_nonpos hn]
    have he := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hp
    have hf := mul_le_mul_of_nonpos_right (abs_le.mp hb).1 hn
    constructor <;> linarith only [he,hf,sq_nonneg (a+b),hp,hn]

theorem pressure (hx : Hull p q δ x z) (hy : Hull p q δ y w)
    (ha : Active p q δ a) (hb : Active p q δ b) :
    |(|x-y| * |a-b| - |z-w| * |billRate a - billRate b|)| ≤ 120000*δ := by
  rw [← abs_mul,← abs_mul]
  apply (abs_abs_sub_abs_le _ _).trans
  have he := abs_le.mp (hx.triangle hy ha.mem)
  have hf := abs_le.mp (hx.triangle hy hb.mem)
  unfold turn at he hf
  rw [abs_le]
  constructor <;> linarith only [he.1,hf.1,he.2,hf.2]
theorem pressure_x (hx : Hull p q δ x z) (hy : Hull p q δ y w)
    (hd : 0 ≤ δ) :
    |x-y|^2 ≤ 96*|(x-y)*(z-w)|+192*(120000*δ) := by
  rw [abs_mul]
  rcases le_total |x-y| (96*|z-w|) with h|h
  · linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (x-y)),hd]
  rcases (abs_nonneg (x-y)).eq_or_lt with he|he
  · rw [← he]; linarith only [hd]
  obtain ⟨r,s,hr,hs,hf⟩ := hull_out (A:=1) (B:=0) hx hy
    (C:=|x-y|/2) (by simp only [one_mul,zero_mul,add_zero];linarith only [he])
  simp only [one_mul,zero_mul,add_zero] at hf
  have hg := (bill_metric hr.1 hs.1).1
  have hp := (abs_le.mp (pressure hx hy hr hs)).2
  linarith only [hp,mul_le_mul_of_nonneg_left hf.le (abs_nonneg (x-y)),
    mul_le_mul_of_nonneg_right h (abs_nonneg (billRate r-billRate s)),
    mul_le_mul_of_nonneg_left hg (abs_nonneg (x-y)),mul_nonneg (abs_nonneg (x-y)) (abs_nonneg (z-w))]

theorem pressure_z (hx : Hull p q δ x z) (hy : Hull p q δ y w)
    (hd : 0 ≤ δ) :
    |z-w|^3 ≤ 8*|(x-y)*(z-w)|+16*(120000*δ) := by
  rw [abs_mul]
  rcases le_total (|z-w|^2) (8*|x-y|) with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg (z-w)),hd]
  rcases (abs_nonneg (z-w)).eq_or_lt with he|he
  · rw [← he]; linarith only [hd]
  obtain ⟨r,s,hr,hs,hf⟩ := hull_out (A:=0) (B:=1) hx hy
    (C:=|z-w|/2) (by simp only [one_mul,zero_mul,zero_add];linarith only [he])
  simp only [one_mul,zero_mul,zero_add] at hf
  have hg := (bill_metric hr.1 hs.1).2
  have hp := (abs_le.mp (pressure hx hy hr hs)).1
  have hm : |r-s| * |z-w|^2 ≤ 2*|z-w| * |r-s|^2 := by
    linarith only [mul_le_mul_of_nonneg_right hf.le
      (mul_nonneg (abs_nonneg (z-w)) (abs_nonneg (r-s)))]
  linarith only [hp,hm,mul_le_mul_of_nonneg_right hf.le (sq_nonneg |z-w|),
    mul_le_mul_of_nonneg_right h (abs_nonneg (r-s)),
    mul_le_mul_of_nonneg_left hg (abs_nonneg (z-w)),mul_nonneg (abs_nonneg (x-y)) (abs_nonneg (z-w))]

theorem pressure_both (hx : Hull p q δ x z) (hy : Hull p q δ y w)
    (hd : 0 ≤ δ) :
    |x-y|^2 + |z-w|^3 ≤ 104*((x-y)*(z-w))+50000000*δ := by
  have he := hx.chord hy hd
  have h : |(x-y)*(z-w)| ≤ (x-y)*(z-w) + 240000*δ := by
    rw [abs_le]
    constructor <;> linarith only [he,hd]
  linarith only [pressure_x hx hy hd,pressure_z hx hy hd,h,hd]

end Impact.Weave
