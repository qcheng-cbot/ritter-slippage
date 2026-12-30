import Impact.Gap.Weak
/-!
By polarizing the weak limits with a positive test profile, a nonnegative
quadratic remainder survives even after centering the price.
-/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

def leftP (p : ℝ → ℝ) (t : ℝ) := p t ^ 3
def q (p : ℝ → ℝ) (t : ℝ) := amp t * p t ^ 5
def mL (p x : ℝ → ℝ) (t : ℝ) := q p t * (w x t)^2
def mR (p x : ℝ → ℝ) (t : ℝ) := leftP p t * (w x t)^2

@[fun_prop] theorem q_cont {p : ℝ → ℝ} (h : Continuous p) : Continuous (q p) := amp_cont.mul (h.pow 5)
@[fun_prop] theorem leftP_cont {p : ℝ → ℝ} (h : Continuous p) : Continuous (leftP p) := h.pow 3
@[fun_prop] theorem mL_cont {p x : ℝ → ℝ} (h : Continuous p) (k : Continuous x) :
    Continuous (mL p x) := (q_cont h).mul ((w_cont k).pow 2)
@[fun_prop] theorem mR_cont {p x : ℝ → ℝ} (h : Continuous p) (k : Continuous x) :
    Continuous (mR p x) := (leftP_cont h).mul ((w_cont k).pow 2)

def rem (p Y x : ℝ → ℝ) (r : ℝ × ℝ) :=
  ((175:ℝ)/4)*mL p x r.1*leftP p r.2 + ((105:ℝ)/4)*q p r.1*mR p x r.2 - 70*cent Y r.1*Y r.2

variable {p Y x : ℝ → ℝ} {h : ℝ}

theorem Signal.rem_cont (s : Signal p Y x) : Continuous (rem p Y x) := by
  have := s.cp
  have := s.cx
  have := s.cy
  unfold rem
  fun_prop

theorem Signal.rem_ge (s : Signal p Y x) {t u : ℝ} (ht : t ∈ unit.closed)
    (hu : u ∈ unit.closed) :
    d*q p t * leftP p u * (w x t-w x u)^2 ≤ rem p Y x (t,u) := by
  have hh := mul_le_mul_of_nonneg_left (excess (x t) (x u))
    (mul_nonneg (mul_nonneg (amp_nn t) (pow_nonneg (s.pos t ht).le 5)) (pow_nonneg (s.pos u hu).le 3))
  unfold rem
  dsimp only
  rw [s.center_eq _ ht,s.norm _ hu]
  simp only [mL,mR,w,q,leftP]
  linarith only [hh]

theorem area_linear {A B C : ℝ × ℝ → ℝ} (c e : Cell) (hh : 0 < h)
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) :
    area c e h (fun r => ((175:ℝ)/4)*A r + ((105:ℝ)/4)*B r - 70*C r) =
      ((175:ℝ)/4)*area c e h A + ((105:ℝ)/4)*area c e h B - 70*area c e h C := by
  unfold area
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_add ((area_int c e hh ha).const_mul _)
    ((area_int c e hh hb).const_mul _)]
  refine Eq.trans ?_ (integral_sub
      (((area_int c e hh ha).const_mul ((175:ℝ)/4)).add ((area_int c e hh hb).const_mul ((105:ℝ)/4)))
      ((area_int c e hh hc).const_mul 70))
  apply integral_congr_ae
  exact ae_of_all _ fun r => by dsimp;ring

theorem Signal.cancel (s : Signal p Y x) :
    prodI (cent Y) Y = prodI (mL p x) (leftP p) ∧
    prodI (cent Y) Y = prodI (q p) (mR p x) := by
  have he (t : ℝ) : cent Y t * Y t = amp t*moment (Y t) := by rw [cent,mul_assoc,phi_mul]
  constructor <;> apply unit.mass_congr <;> intro t ht <;>
    rw [he t,s.moment_eq t (unit.sub ht)] <;> simp only [mL,mR,q,leftP] <;> ring

theorem Signal.area_eq (s : Signal p Y x) (hh : 0 < h) :
    area unit unit h (rem p Y x) =
      70*prodI (D h Y) (cent Y) - ((175:ℝ)/4)*prodI (D h (leftP p)) (mL p x) - ((105:ℝ)/4)*prodI (E h (q p)) (mR p x) := by
  have hp := s.cp
  have hx := s.cx
  have hy := s.cy
  rw [←diag_L hh (cent_cont hy) hy,←diag_L hh (mL_cont hp hx) (leftP_cont hp),
    ←diag_R hh (q_cont hp) (mR_cont hp hx)]
  have he : rem p Y x = fun r : ℝ × ℝ =>
      ((175:ℝ)/4)*(mL p x r.1*leftP p r.2)+((105:ℝ)/4)*(q p r.1*mR p x r.2)-70*(cent Y r.1*Y r.2) := by
    ext r
    unfold rem
    ring
  rw [he,area_linear (A:=fun r => mL p x r.1*leftP p r.2)
    (B:=fun r => q p r.1*mR p x r.2) (C:=fun r => cent Y r.1*Y r.2) _ _
    hh (by fun_prop) (by fun_prop) (by fun_prop)]
  unfold diag
  rw [← s.cancel.1,← s.cancel.2]
  ring

theorem Signal.energy {Z f g : ℝ → ℝ} (s : Signal p Y x)
    (hs : Weak Y Z) (hl : Weak (leftP p) f) (hr : Weak (flip (q p)) (flip g)) :
    Tendsto (fun n => area unit unit (step n) (rem p Y x)) atTop
      (𝓝 (70*prodI Z (cent Y) - ((175:ℝ)/4)*prodI f (mL p x) - ((105:ℝ)/4)*prodI g (mR p x))) := by
  simp only [s.area_eq (step_pos _)]
  exact (((hs.lim (cent_cont s.cy)).const_mul 70).sub
    ((hl.lim (mL_cont s.cp s.cx)).const_mul ((175:ℝ)/4))).sub ((hr.right (mR_cont s.cp s.cx)).const_mul ((105:ℝ)/4))

theorem Weak.replace {a b g : ℝ → ℝ} (k : Weak a g)
    (hb : Continuous b) (he : ∀ t ∈ unit.closed, b t = a t) : Weak b g := by
  refine ⟨hb,k.ig,?_⟩
  intro v hv
  have he' (n : ℕ) : prodI (D (step n) b) v = prodI (D (step n) a) v := by
    apply unit.mass_congr
    intro t ht
    have h1 : unit.mass (fun u => wt (step n) (t-u) * b u) =
        unit.mass (fun u => wt (step n) (t-u) * a u) := by
      apply unit.mass_congr
      intro u hu
      rw [he u (unit.sub hu)]
    rw [D,D,he t (unit.sub ht),h1]
  simp only [he']
  exact k.lim hv

end Impact.Gap
