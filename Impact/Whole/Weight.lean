import Impact.Gap.Monomial
import Impact.Gap.Potential
/-! A quadratic weight for a linear estimate on the Abel integral.
The polynomial inequality is proved separately on two rays. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Whole
open Gap
set_option maxHeartbeats 1800000

def profile (t : ℝ) := 1+5*t-5*t^2
def profileD (t : ℝ) := ell t*(1+20*t-32*t^2)
def cp (x : ℝ) := 72-1159*x^3+1440*x^4+1198*x^7-2304*x^8+800*x^11

private theorem split_left {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ 72*(6*x+6*y)^11-1159*(5*x)^3*(6*x+6*y)^8+1440*(5*x)^4*(6*x+6*y)^7+
        1198*(5*x)^7*(6*x+6*y)^4-2304*(5*x)^8*(6*x+6*y)^3+800*(5*x)^11 := by
  apply le_trans (b:=51980395680*x^7*y^2*(x-2*y)^2) (by positivity)
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem poly_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cp x := by
  rcases le_total x (5/6) with h|h
  · have hh := split_left hx (sub_nonneg.mpr h)
    rw [show 6*x + 6*(5/6-x) = 5 by ring] at hh
    unfold cp
    linarith only [hh]
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le h
  unfold cp
  ring_nf
  positivity

theorem profile_pos {t : ℝ} (ht : t ∈ unit.closed) : 0 < profile t := by
  change t ∈ Icc (0:ℝ) 1 at ht
  unfold profile
  linarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

theorem lower {t : ℝ} (ht : 0 < t) :
    20/9 * profile t - 111/4*(t-1/2) ≤ profileD t := by
  let x := t^(1/4:ℝ)
  have hx : 0 < x := by unfold x;positivity
  have he : x^4 = t := by
    rw [show x=t^(1/4:ℝ) from rfl,←Real.rpow_mul_natCast ht.le,
      show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one]
  have hw : ell t = (x^3)⁻¹ := by
    rw [ell,show x=t^(1/4:ℝ) from rfl,←Real.rpow_mul_natCast ht.le,
      ← Real.rpow_neg ht.le,show -((1:ℝ)/4*↑(3:ℕ))=-3/4 by norm_num]
  have hp := poly_nn hx.le
  rw [profileD,hw,inv_mul_eq_div]
  apply (le_div_iff₀ (pow_pos hx 3)).mpr
  unfold profile cp at *
  rw [←he]
  linarith only [hp]

theorem wprofile : Weak profile profileD := by
  have h := (weak_one.add ((weak_monomial 1).scale 5)).sub ((weak_monomial 2).scale 5)
  convert h using 1
  · ext t; unfold profile;ring
  · ext t;unfold profileD;norm_num [coeff];ring

theorem symmetric : Gap.flip profile = profile := by ext t;unfold Gap.flip profile;ring

theorem right_weak : Weak (Gap.flip profile) (Gap.flip (Gap.flip profileD)) := by
  rw [symmetric,show Gap.flip (Gap.flip profileD) = profileD by ext t;simp [Gap.flip]]
  exact wprofile

theorem potential {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    B * profile t ≤ profileD t + Gap.flip profileD t := by
  have hp := profile_pos (show t ∈ unit.closed from ⟨ht.le,ht'.le⟩)
  have ha := lower ht
  have hb := lower (sub_pos.mpr ht')
  rw [show profile (1-t) = profile t from congrFun symmetric t] at hb
  unfold Gap.flip
  linarith only [ha,hb,mul_le_mul_of_nonneg_right B_le hp.le,hp]

end Impact.Whole

