import Impact.Phase.Cross
/-! Quantitative bounds on the cutoff and its two weights. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Phase
open Moving Strict Choice
open Relax hiding cut reflect

def taper (r : ℝ) := lip r+1
def lipCo (r K l : ℝ) := (2*taper r+(1/l)*(2*K))/l
variable {a b : ℝ → ℝ} {r c K l M t u : ℝ}

theorem taper_pos (hr : 0 < r) : 0 < taper r := add_pos (lip_pos hr) zero_lt_one

theorem cut_abs (c r t : ℝ) : |cut c r t| ≤ 1 := (abs_of_nonneg (cut_nn _ _ _)).trans_le (cut_le _ _ _)

theorem cut_reg (c : ℝ) (hr : 0 < r) : Regular (cut c r) (taper r) := by
  intro t u
  rcases le_total |u-t| 1 with h|h
  · exact (cut_lip hr c t u).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (rad_low h) (abs_nonneg _) (taper_pos hr).le)
  have he : 1 ≤ rad (u-t) := Real.one_le_rpow h (by norm_num)
  have hf : 1 ≤ taper r := le_add_of_nonneg_left (lip_pos hr).le
  refine le_trans ?_ (one_le_mul_of_one_le_of_one_le hf he)
  rw [abs_le]
  constructor <;> linarith only [cut_nn c r t,cut_nn c r u,cut_le c r t,cut_le c r u]

theorem Band.den (ha : Band a l M K) (hb : Band b l M K) (t : ℝ) : l ≤ a t+b t :=
  (ha.span t).1.trans (le_add_of_nonneg_right (hb.pos_at _).le)

theorem Band.co (ha : Band a l M K) (hb : Band b l M K) (c r t : ℝ) :
    |coeff a b c r t| ≤ 1/l := by
  have hp := ha.low.trans_le (ha.den hb t)
  rw [coeff,abs_of_nonneg (by positivity)]
  exact div_le_div₀ zero_le_one (by nlinarith only [cut_nn c r t,cut_le c r t]) ha.low
    (ha.den hb t)

theorem Band.identity (ha : Band a l M K) (hb : Band b l M K) (c r t : ℝ) :
    coeff a b c r t*(a t+b t) = cut c r t ^2 :=
  div_mul_cancel₀ _ (ha.low.trans_le (ha.den hb t)).ne'

theorem Band.regular (ha : Band a l M K) (hb : Band b l M K) (c : ℝ) (hr : 0 < r) :
    Regular (coeff a b c r) (lipCo r K l) := by
  intro t u
  have hp := taper_pos hr
  have h1 : |(cut c r u)^2-(cut c r t)^2| ≤ 2*(taper r*rad (u-t)) := by
    rw [sq_sub_sq,abs_mul]
    apply mul_le_mul _ (cut_reg c hr t u) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [cut_abs c r u,cut_abs c r t])
  have h2 : |coeff a b c r t*((a u-a t)+(b u-b t))| ≤ 1/l*(2*K*rad (u-t)) := by
    rw [abs_mul]
    apply mul_le_mul (ha.co hb _ _ _) _ (abs_nonneg _) (div_nonneg zero_le_one ha.low.le)
    exact (abs_add_le _ _).trans (by linarith only [ha.reg t u,hb.reg t u])
  have hi : |(coeff a b c r u-coeff a b c r t)*(a u+b u)| ≤
      2*(taper r*rad (u-t)) + 1/l*(2*K*rad (u-t)) := by
    have he : (coeff a b c r u-coeff a b c r t)*(a u+b u) =
        ((cut c r u)^2-(cut c r t)^2)-coeff a b c r t*((a u-a t)+(b u-b t)) := by
      linarith only [ha.identity hb c r u,ha.identity hb c r t]
    rw [he]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  rw [abs_mul,abs_of_pos (ha.low.trans_le (ha.den hb u))] at hi
  rw [lipCo,div_mul_eq_mul_div,le_div_iff₀ ha.low]
  refine (mul_le_mul_of_nonneg_left (ha.den hb u) (abs_nonneg _)).trans (hi.trans_eq ?_)
  ring

theorem Band.co_nice (ha : Band a l M K) (hb : Band b l M K) (c r : ℝ) :
    Nice (coeff a b c r) :=
  ⟨1/l,((cut_nice c r).meas.pow_const 2).div
    (ha.field.meas.add hb.field.meas),ha.co hb c r⟩

theorem lipCo_pos (hr : 0 < r) (hk : 0 < K) (hl : 0 < l) :
    0 < lipCo r K l := by have hp := taper_pos hr;unfold lipCo;positivity

end Impact.Phase

