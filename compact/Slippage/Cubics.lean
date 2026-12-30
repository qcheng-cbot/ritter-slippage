import Slippage.Inverse

/- 43  Slim.Cubic -/
section
/-! A comparison with two cubics, valid without a final inventory constraint. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Light
open Gap

def P (t : ℝ) := 1 + (2/5)*t + (29/5)*t^2 - 6*t^3
def b (t : ℝ) := 139/500 - (86/125)*t + (118/125)*t^2 - (21/50)*t^3
def Q (t : ℝ) := b t*(P t)^2
def loss (c : ℝ) := 25/128*(c+49/5000)^2

@[fun_prop] theorem cont_P : Continuous P := by unfold P; fun_prop
@[fun_prop] theorem cont_b : Continuous b := by unfold b; fun_prop
@[fun_prop] theorem cont_Q : Continuous Q := by unfold Q; fun_prop
@[fun_prop] theorem cont_loss : Continuous loss := by unfold loss; fun_prop

theorem P_ge {t : ℝ} (ht : t ∈ unit.closed) : 1 ≤ P t := by
  change 0 ≤ t ∧ t ≤ 1 at ht
  unfold P
  linarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.2),
    mul_nonneg ht.1 (sub_nonneg.mpr ht.2),ht.1]

theorem b_ge {t : ℝ} (ht : t ∈ unit.closed) : 57/500 ≤ b t := by
  change 0 ≤ t ∧ t ≤ 1 at ht
  have h : 0 ≤ 105*t^2-131*t+41 := by nlinarith only [sq_nonneg (210*t-131)]
  unfold b
  linarith only [mul_nonneg (sub_nonneg.mpr ht.2) h]

theorem b_pos {t : ℝ} (ht : t ∈ unit.closed) : 0 < b t :=
  lt_of_lt_of_le (by norm_num) (b_ge ht)

theorem plus {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (c : ℝ) :
    c*u^2*x ≤ x^4+x^2+u*x^2+loss c*u^3 := by
  unfold loss
  linarith only [sq_nonneg (x^2-x),
    mul_nonneg hx (sq_nonneg (x-7/100*u)),
    mul_nonneg hu (sq_nonneg (64/25*x-(c+49/5000)*u))]

theorem minus {u x c : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hc : 57/500 ≤ c) :
    -(c*u^2*x) ≤ x^4+x^2-u*x^2+loss c*u^3 := by
  have he : (53:ℝ)^2/1000000 ≤ loss c := by
    unfold loss
    nlinarith only [hc,sq_nonneg (c-57/500)]
  linarith only [sq_nonneg (x^2-x),
    mul_nonneg hx (sq_nonneg (x-13/50*u)),
    mul_nonneg hu (sq_nonneg (x-53/200*u)),
    mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (sq_nonneg u) hx),
    mul_nonneg (sub_nonneg.mpr he) (pow_nonneg hu 3)]

theorem charge {t : ℝ} (ht : t ∈ unit.closed) (Y z : ℝ) :
    b t*(Y*|Y|)*z ≤ z^4 + z^2 + Y*(z*|z|)+loss (b t)*|Y|^3 := by
  have hp := plus (abs_nonneg Y) (abs_nonneg z) (b t)
  have hm := minus (abs_nonneg Y) (abs_nonneg z) (b_ge ht)
  rcases le_total 0 Y with h|h <;> rcases le_total 0 z with g|g <;>
    simp only [abs_of_nonneg,abs_of_nonpos,h,g] at * <;> linarith only [hp,hm]

theorem mixed {t : ℝ} (ht : t ∈ unit.closed) (Y : ℝ) (m : Mix) :
    b t*(Y*|Y|)*m.z ≤ m.cost + m.x * Y + loss (b t)*|Y|^3 := by
  have hp := charge ht Y m.buy.z
  have hn := charge ht Y (-m.sell.z)
  rw [abs_of_nonneg m.buy.zn] at hp
  rw [abs_neg,abs_of_nonneg m.sell.zn] at hn
  have hl : 0 ≤ loss (b t)*|Y|^3 := by unfold loss; positivity
  unfold Mix.cost Mix.a Mix.b Mix.x Mix.z Side.e Side.p Side.q
  linarith only [mul_le_mul_of_nonneg_left hp m.buy.dn, mul_le_mul_of_nonneg_left hn m.sell.dn,
    mul_le_mul_of_nonneg_right m.space hl]

end Impact.Light
end
end

/- 44  Slim.Approx -/
section
/-! Rational upper and lower approximants at two fourth-root coordinates. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Light
open Gap

def ln (t : ℝ) := 1836000*t+975392
def ld (t : ℝ) := 1166875*t^2+1610794*t+33723
def hn (t : ℝ) := 780625*t^2+4832382*t+453681
def hd (t : ℝ) := t*(4876960*t+1189728)

theorem ld_pos {t : ℝ} (ht : 0 < t) : 0 < ld t := by unfold ld; positivity
theorem hd_pos {t : ℝ} (ht : 0 < t) : 0 < hd t := by unfold hd; positivity

private theorem lower_factor {x : ℝ} (hx : 0 ≤ x) : ln (x^4)*x^3 ≤ ld (x^4) := by
  have h := mul_nonneg (mul_nonneg (sq_nonneg (x-1)) (sq_nonneg (5*x-3)))
    (show 0 ≤ 46675*x^4+75920*x^3+67446*x^2+19984*x+3747 by positivity)
  unfold ln ld
  linarith only [h]

private theorem higher {x : ℝ} (hx : 0 ≤ x) :
    x*(4876960*x^4+1189728) ≤ hn (x^4) := by
  have h := mul_nonneg (mul_nonneg (sq_nonneg (x-1)) (sq_nonneg (5*x-3)))
    (show 0 ≤ 31225*x^4+99920*x^3+202338*x^2+136656*x+50409 by positivity)
  unfold hn
  linarith only [h]

theorem rational_limits {t : ℝ} (ht : 0 < t) :
    ln t/ld t ≤ ell t ∧ ell t ≤ hn t/hd t := by
  let x := t^(1/4:ℝ)
  have hp : 0 < x := Real.rpow_pos_of_pos ht _
  have h4 : x^4 = t := by
    unfold x
    rw [←Real.rpow_mul_natCast ht.le,show (1/4:ℝ)*↑(4:ℕ)=1 by norm_num,Real.rpow_one]
  have he : x^3*ell t = 1 := by
    unfold x ell
    rw [←Real.rpow_mul_natCast ht.le,←Real.rpow_add ht,
      show (1/4:ℝ)*↑(3:ℕ)+ -3/4 = 0 by norm_num,Real.rpow_zero]
  constructor
  · rw [div_le_iff₀ (ld_pos ht)]
    apply le_of_mul_le_mul_left _ (pow_pos hp 3)
    rw [←mul_assoc,he,one_mul,mul_comm,←h4]
    exact lower_factor hp.le
  · rw [le_div_iff₀ (hd_pos ht)]
    have h : ell t*t = x := by
      calc
        _ = x^3 * ell t * x := by linear_combination -(ell t) * h4
        _ = x := by rw [he,one_mul]
    rw [hd,←mul_assoc,h,←h4]
    exact higher hp.le

theorem lift_linear {a b l r y : ℝ} (hl : l ≤ y) (hu : y ≤ r)
    (hf : 0 ≤ a*l+b) (hg : 0 ≤ a*r+b) : 0 ≤ a*y+b := by
  rcases le_total 0 a with h|h
  · exact hf.trans (add_le_add (mul_le_mul_of_nonneg_left hl h) le_rfl)
  · exact hg.trans (add_le_add (mul_le_mul_of_nonpos_left hu h) le_rfl)

end Impact.Light
end
end

/- 45  Slim.Data -/
section
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Light
open Gap
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000
set_option Elab.async false

def f (t : ℝ) := 1+8/5*t^1+928/25*t^2-256/5*t^3
def g (t : ℝ) := 2639218733/3304640625-1318454688/84734375*t^1+6284959872/84734375*t^2-787049587072/3304640625*t^3+716288866816/1101546875*t^4-1597229912064/1101546875*t^5+7832781553664/3304640625*t^6-2668885049344/1101546875*t^7+290614935552/220309375*t^8-12683575296/44061875*t^9
def sideA (t : ℝ) := 2*b t*P t*f t
def sideB (t : ℝ) := g t
def need (t : ℝ) := 3*(4443/50)*(P t)^2*loss (b t)

theorem weak_P : Weak P (fun t => ell t * f t) := by
  convert (((((weak_monomial 0).scale (1)).add ((weak_monomial 1).scale (2/5))).add ((weak_monomial 2).scale (29/5))).add ((weak_monomial 3).scale (-6))) using 1
  · ext t; unfold P; ring
  · ext t; norm_num [f,coeff]; ring

theorem weak_Q : Weak (Gap.flip Q) (Gap.flip fun t => ell (1-t) * g t) := by
  convert (((((((((((weak_monomial 0).scale (513/3125)).add ((weak_monomial 1).scale (216/125))).add ((weak_monomial 2).scale (3672/3125))).add ((weak_monomial 3).scale (-11619/625))).add ((weak_monomial 4).scale (264753/12500))).add ((weak_monomial 5).scale (51369/1250))).add ((weak_monomial 6).scale (-811909/6250))).add ((weak_monomial 7).scale (176469/1250))).add ((weak_monomial 8).scale (-9108/125))).add ((weak_monomial 9).scale (378/25))) using 1
  · ext t; unfold Gap.flip Q b P;ring
  · ext t; simp only [Gap.flip,sub_sub_cancel]; norm_num [g,coeff]; ring

end Impact.Light
end
end

