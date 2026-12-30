import Impact.Basic
/-! A polynomial criterion for nonnegativity on a half-line. It avoids
testing a choice of the real roots of a cubic for each parameter. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Rank
namespace Quartic

def S (D A C : ℝ) := A^2+12*D*C

def Q (D A B C : ℝ) := 27*D*B^2+2*A^3-72*D*A*C

def disc (D A B C : ℝ) := 4*(S D A C)^3 - (Q D A B C)^2

def Accept (D A B C : ℝ) : Prop :=
  0 ≤ C ∧ (((0 ≤ A ∨ 0 ≤ 4*D*C-A^2) ∧
    (0 ≤ B ∨ Q D A B C ≤ 0 ∨ 0 ≤ disc D A B C)) ∨
    (0 ≤ B ∧ 0 ≤ Q D A B C ∧ disc D A B C ≤ 0))

variable {D A B C z d r : ℝ}

theorem root_data (h : 0 < D) (hc : 0 ≤ C) (A : ℝ) :
    ∃ d r : ℝ, 0 ≤ d ∧ 0 ≤ r ∧ d^2 = S D A C ∧
      d = 6*D*r^2+A ∧ C = r^2*(A+3*D*r^2) ∧ 0 ≤ A+3*D*r^2 := by
  have hp : A^2 ≤ S D A C := le_add_of_nonneg_right (by positivity)
  let d := Real.sqrt (S D A C)
  let r := Real.sqrt ((d-A)/(6*D))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd' : d^2 = S D A C := Real.sq_sqrt (le_trans (sq_nonneg A) hp)
  have hb : |A| ≤ d := le_of_sq_le_sq (by rw [sq_abs,hd'];exact hp) hd
  have hl := (abs_le.mp hb).2
  have hr : r^2 = (d-A)/(6*D) := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hl) (by positivity))
  have he : d = 6*D*r^2+A := by rw [hr,mul_div_cancel₀ _ (by positivity)];ring
  refine ⟨d,r,hd,Real.sqrt_nonneg _,hd',he,?_,by linarith only [he,(abs_le.mp hb).1]⟩
  rw [he] at hd'
  unfold S at hd'
  apply mul_left_cancel₀ h.ne'
  linarith only [hd']

theorem criterion (h : 0 < D) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (he : d^2 = S D A C) (hf : d = 6*D*r^2+A) (hk : C = r^2*(A+3*D*r^2))
    (ha : Accept D A B C) : 0 ≤ B+2*r*(A+2*D*r^2) := by
  let L := 2*r*(A+2*D*r^2)
  have hq : Q D A B C-2*d^3=27*D*(B^2-L^2) := by
    unfold Q L
    rw [hf,hk]
    ring
  have hv : disc D A B C = (2*d^3)^2 - Q D A B C^2 := by
    unfold disc
    rw [←he]
    ring
  have hp : 0 ≤ 2*d^3 := by positivity
  have hw : 0 < 27*D := by positivity
  rcases ha.2 with ⟨hx,hy⟩|⟨hb,hq',hx⟩
  · have hz : 0 ≤ d+2*A := by
      rcases hx with hx|hx
      · positivity
      have hy' : -2*A ≤ d := le_of_sq_le_sq (by rw [he];unfold S;linarith only [hx]) hd
      linarith only [hy']
    have hl : 0 ≤ L := mul_nonneg (by positivity) (by linarith only [hf,hz])
    change 0 ≤ B+L
    rcases hy with hy|hy
    · exact add_nonneg hy hl
    have hi : Q D A B C ≤ 2*d^3 := by
      rcases hy with hy|hy
      · exact hy.trans hp
      rw [hv] at hy
      exact le_of_sq_le_sq (sub_nonneg.mp hy) hp
    have hr' : B^2 ≤ L^2 := sub_nonpos.mp (nonpos_of_mul_nonpos_right
      (hq ▸ sub_nonpos.mpr hi) hw)
    have ht := le_of_sq_le_sq (show (-B)^2 ≤ L^2 by rwa [neg_sq]) hl
    linarith only [ht]
  rw [hv] at hx
  have hi : 2*d^3 ≤ Q D A B C := le_of_sq_le_sq (sub_nonpos.mp hx) hq'
  have hr' : L^2 ≤ B^2 := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (hq ▸ sub_nonneg.mpr hi) hw)
  have ht := le_of_sq_le_sq (show (-L)^2 ≤ B^2 by rwa [neg_sq]) hb
  change 0 ≤ B+L
  linarith only [ht]

theorem positive (h : 0 < D) (ha : Accept D A B C) (hz : 0 ≤ z) :
    0 ≤ D*z^4 + A*z^2 + B*z + C := by
  obtain ⟨d,r,hd,hr,he,hf,hk,hh⟩ := root_data h ha.1 A
  have hl := criterion h hd hr he hf hk ha
  have hg : 0 ≤ D*z^2+2*D*r*z+(A+3*D*r^2) :=
    add_nonneg (by positivity) hh
  linarith only [hk,mul_nonneg hz hl,mul_nonneg (sq_nonneg (z-r)) hg]

end Quartic
end Impact.Rank

