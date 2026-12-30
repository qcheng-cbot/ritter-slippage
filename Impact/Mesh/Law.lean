import Impact.Mesh.Ends
/-! The projection estimate of order three halves for an optimal mixture.
Only the original horizon is charged in this argument. -/
noncomputable section
namespace Impact.Mesh
open Phase Relax
variable {m : ℝ → Mix} {n : ℕ} {h : ℝ}

def loss (m : ℝ → Mix) (h a : ℝ) :=
  project (X m) (Z m) h a - I m + scale * (rad h)^2

theorem Best.loss (hm : Best m) : Loss (Mesh.loss m) := by
  have hp := hm.profile
  constructor
  · intro n h hn a ha hb
    unfold Mesh.loss
    rcases ha.eq_or_lt with e|e
    · subst a
      rw [hp.exact hn]
      exact add_nonneg (sub_nonneg.mpr (hm.below _)) (mul_nonneg scale_pos.le (sq_nonneg _))
    linarith only [hm.edge hn e hb]
  · intro n h hn
    rw [Mesh.loss,hp.exact hn]
    have hi : rad h ≤ 1 := by
      rw [rad_eq hn.pos.le]
      exact Real.rpow_le_one hn.pos.le hn.le (by norm_num)
    have hh := hm.above (equal n hn.nat) (h:=h) (by
      have he := equal_mesh hn.nat
      rw [hn.width] at he
      exact he)
    linarith only [hh,mul_le_mul_of_nonneg_left hi (mul_nonneg scale_pos.le (rad_nn h))]
  · intro n h hn a ha hb
    unfold Mesh.loss
    linarith only [(abs_le.mp (hp.shift hn ha hb.le)).1]
  · intro n h hn a ha hb
    unfold Mesh.loss
    linarith only [hp.join hn ha hb.le,mul_nonneg scale_pos.le (sq_nonneg (rad (h/2)))]

theorem Best.accurate (hm : Best m) (hn : Step n h) :
    0 ≤ record (equal n hn.nat) (X m) (Z m) - I m ∧
    record (equal n hn.nat) (X m) (Z m) - I m ≤ 99000000000000 * rad h ^ 2 := by
  have hh := hm.loss.bound hn
  rw [Mesh.loss,hm.profile.exact hn,allowance,scale] at hh
  exact ⟨sub_nonneg.mpr (hm.below _),by linarith only [hh]⟩

def meshError (n : ℕ) := rad (1/(n:ℝ))^2

theorem meshError_eq (hn : 0 < n) :
    meshError n = 1 / (n:ℝ)^(3/2:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [meshError,sq,rad_sq (by positivity),Real.div_rpow (by norm_num) hp.le,
    Real.one_rpow]

theorem Step.of_nat (hn : 0 < n) : Step n (1/(n:ℝ)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨hn,by positivity,mul_div_cancel₀ _ hp.ne'⟩

theorem grid_bound (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s)
    (hu : ∀ w, (equal n hn).Balanced w → 0 ≤ (equal n hn).J w + s*(equal n hn).D w) :
    threshold ≤ s + 198000000000000000 * meshError n := by
  obtain ⟨m,hm⟩ := exists_best
  obtain ⟨w,hw,ha,hb,hj⟩ := hm.compress (equal n hn)
  have ht := hu w hw
  rw [Tiles.D_eq,hj,hb] at ht
  have hd : 1/2000 ≤ A m+B m := by linarith only [hm.size,hm.norm]
  have he : 0 ≤ meshError n := sq_nonneg _
  have hh : record (equal n hn) (X m) (Z m) - I m ≤ 99000000000000*meshError n :=
    (hm.accurate (Step.of_nat hn)).2
  apply le_of_mul_le_mul_right _ (by linarith only [hd] : 0 < A m+B m)
  linarith only [ht,hm.zero,hh,mul_le_mul_of_nonneg_right hd he,mul_le_mul_of_nonneg_left ha hs]

end Impact.Mesh
