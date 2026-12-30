import Impact.Gap.Panels
/-! Uniform pointwise certificates over the entire closed panel. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap
namespace Panels

structure Band where
  l : ℕ
  r : ℕ
  zl : Line
  zu : Line
  vl : Line
  vu : Line

def Band.ok (b : Band) (c : Code) (h a : Ramp) : Bool :=
  decide (b.l < b.r) && decide (b.r ≤ S) &&
  b.zl.lower S Y b.l b.r && b.zu.upper S Y &&
  b.vl.lower S Y (S-b.r) (S-b.l) && b.vu.upper S Y &&
  safe b.l b.r (foot c a b.zl) &&
  safe b.l b.r (face c h b.zl b.vl) && safe b.l b.r (face c h b.zl b.vu) &&
  safe b.l b.r (face c h b.zu b.vl) && safe b.l b.r (face c h b.zu b.vu)

variable {c : Code} {h a : Ramp}

def Valid (p : Profile c) (h a : Ramp) (t : ℝ) : Prop :=
  a.atT t * amp t * p.p t^2 ≤ pow34 t ∧
    0 ≤ score p (h.atT t) t (pow34 t) (pow34 (1-t))

theorem Band.sound (p : Profile c) {b : Band}
    (hh : 0 < (h.width:ℝ)) (ha : 0 < (a.width:ℝ))
    (hb : b.ok c h a = true) {t : ℝ} (hl : (b.l:ℝ) ≤ S*t) (hr : (S:ℝ)*t ≤ b.r) :
    Valid p h a t := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lt,le⟩,zl⟩,zu⟩,vl⟩,vu⟩,fo⟩,f1⟩,f2⟩,f3⟩,f4⟩ := hb
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg b.l).trans hl) Spos
  have he : (S:ℝ)*t ≤ S := hr.trans (by exact_mod_cast le)
  have ht1 : 0 ≤ 1-t := sub_nonneg.mpr (le_of_mul_le_mul_left (by simpa) Spos)
  have hl' : (↑(S-b.r):ℝ) ≤ S*(1-t) := by rw [Nat.cast_sub le];linarith
  have hr' : (S:ℝ)*(1-t) ≤ ↑(S-b.l) := by rw [Nat.cast_sub (lt.le.trans le)];linarith
  have lz := (div_le_iff₀' Ypos).2 (Line.lower_sound Spos Ypos zl hl hr)
  have uz := (le_div_iff₀' Ypos).2 (Line.upper_sound Spos Ypos zu ht)
  have lv := (div_le_iff₀' Ypos).2 (Line.lower_sound Spos Ypos vl hl' hr')
  have uv := (le_div_iff₀' Ypos).2 (Line.upper_sound Spos Ypos vu ht1)
  exact ⟨(foot_sound p a _ ha hl hr le fo).trans lz, inside p (h.atT t) t lz uz lv uv
    (face_sound p h _ _ hh hl hr le f1) (face_sound p h _ _ hh hl hr le f2)
    (face_sound p h _ _ hh hl hr le f3) (face_sound p h _ _ hh hl hr le f4)⟩

def cover (c : Code) (h : Ramp) (a : Ramp) (r : ℕ) : ℕ → List Band → Bool
  | l, [] => l == r
  | l, b::bs => (l == b.l) && b.ok c h a && cover c h a r b.r bs

theorem cover_sound (p : Profile c) {l r : ℕ} {bs : List Band}
    (hh : 0 < (h.width:ℝ)) (ha : 0 < (a.width:ℝ))
    (hb : cover c h a r l bs = true) {t : ℝ} (hl : (l:ℝ) < S*t) (hr : (S:ℝ)*t ≤ r) :
    Valid p h a t := by
  induction bs generalizing l with
  | nil =>
    simp only [cover,beq_iff_eq] at hb
    rw [hb] at hl
    exact (hl.not_ge hr).elim
  | cons b bs ih =>
    simp only [cover,Bool.and_eq_true,beq_iff_eq] at hb
    rw [hb.1.1] at hl
    rcases le_or_gt ((S:ℝ)*t) b.r with e|e
    · exact Band.sound p hh ha hb.1.2 hl.le e
    · exact ih hb.2 e

theorem Valid.potential (p : Profile c) {t : ℝ} (hv : Valid p h a t)
    (ht : t ∈ unit.closed) (h0 : 0 < t) (h1 : t < 1) :
    h.atT t * rho p.p t + 0*amp t^2*p.p t^8 ≤
      ((175:ℝ)/4)*(ell t*p.f t)*q p.p t + ((105:ℝ)/4)*(ell (1-t)*p.g t)*leftP p.p t := by
  have hh := mul_nonneg hv.2 (mul_nonneg (pow_nonneg (p.pos t ht).le 3)
    (mul_nonneg (ell_nn h0.le) (ell_nn (sub_nonneg.mpr h1.le))))
  unfold score at hh
  unfold rho q leftP
  linear_combination hh -
    (0 * amp t^2 * p.p t ^ 8 - ((105:ℝ)/4) * ell (1-t) * p.g t * p.p t^3) * (pow34_mul h0)
    - (h.atT t * ell t * amp t*p.p t^5 - ((175:ℝ)/4)*ell t*p.f t*amp t*p.p t^5 + 0*pow34 t*ell t*amp t^2*p.p t^8) *
      (pow34_mul (sub_pos.mpr h1))

end Panels
end Impact.Gap
