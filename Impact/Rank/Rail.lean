import Impact.Rank.Ticket

/-! Interval bounds on two adjacent time knots. All inequalities are
interpolated with the same pair of nonnegative coefficients. -/
noncomputable section
namespace Impact.Rank

def blend (a b x y : ℝ) := a*x+b*y
def Fits (a b : ℝ) (u v : Rail) (x : ℝ) :=
  ∀ s : ℤ, blend a b (u.lower s) (v.lower s) ≤ s*x

variable {a b x y : ℝ} {u v r t : Rail}

theorem fits_iff :
    Fits a b u v x ↔ blend a b u.lo v.lo ≤ x ∧ x ≤ blend a b u.hi v.hi := by
  constructor
  · intro h
    have hp := h 1
    have hn := h (-1)
    norm_num [Rail.lower,blend] at hp hn ⊢
    exact ⟨hp,by linarith⟩
  · rintro ⟨hl,hh⟩ s
    by_cases hs : s < 0
    · simp only [Rail.lower,if_pos hs,Int.cast_mul]
      have he : (s:ℝ) ≤ 0 := by exact_mod_cast hs.le
      unfold blend at *
      linarith only [mul_le_mul_of_nonpos_left hh he]
    simp only [Rail.lower,if_neg hs,Int.cast_mul]
    have he : (0:ℝ) ≤ s := by exact_mod_cast le_of_not_gt hs
    unfold blend at *
    linarith only [mul_le_mul_of_nonneg_left hl he]

theorem Fits.add (h : Fits a b u v x) (k : Fits a b r t y) :
    Fits a b (u.add r) (v.add t) (x+y) := by
  rw [fits_iff] at *
  simp only [blend,Rail.add,Int.cast_add] at *
  constructor <;> linarith

theorem Fits.mul (h : Fits a b u v x) (s : ℤ) :
    Fits a b (Rail.mul s u) (Rail.mul s v) (s*x) := by
  rw [fits_iff] at *
  unfold Rail.mul
  split
  · rename_i hs
    have he : (s:ℝ) ≤ 0 := by exact_mod_cast hs.le
    simp only [blend,Int.cast_mul] at *
    exact ⟨by linarith only [mul_le_mul_of_nonpos_left h.2 he],
      by linarith only [mul_le_mul_of_nonpos_left h.1 he]⟩
  · rename_i hs
    have he : 0 ≤ (s:ℝ) := by exact_mod_cast le_of_not_gt hs
    simp only [blend,Int.cast_mul] at *
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 he],
      by linarith only [mul_le_mul_of_nonneg_left h.2 he]⟩

theorem Fits.zero (a b : ℝ) : Fits a b Rail.zero Rail.zero 0 := by
  simp [fits_iff,blend,Rail.zero]

theorem Fits.proj {u v : Site} (hf : Fits a b u.first v.first (fieldScale*x))
    (hs : Fits a b u.second v.second (fieldScale*y)) (d : Dir) :
    Fits a b (u.along d) (v.along d) (scale*fieldScale*d.proj x y) := by
  have hp : (scale:ℝ) ≠ 0 := by norm_num [scale]
  convert (hf.mul d.a).add (hs.mul d.b) using 1
  unfold Dir.proj Dir.dot
  field_simp

theorem blend_const (he : a+b=1) (x : ℝ) : blend a b x x = x := by
  unfold blend
  rw [←add_mul,he,one_mul]

theorem blend_mono (ha : 0 ≤ a) (hb : 0 ≤ b) {i j k l : ℝ} (h : i ≤ k) (g : j ≤ l) :
    blend a b i j ≤ blend a b k l :=
  add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left g hb)

end Impact.Rank
