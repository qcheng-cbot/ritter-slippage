from bands import *
from profilegen import deriv
def form(x,n=1):
    return ' +\n    '.join(f'{u}*i^{4*k+n}' for k,u in enumerate(x) if u>0)
def generate():
    return f"""import Impact.Gap.Mass
/-! Exact zeroth and first weighted moments for the polynomial profile. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap.Panels

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 512
def denom : ℕ := {Den}
def scaleR : ℕ := {U}
def K : ℕ := {K}
def cap (i : ℕ) : Z :=
  ⟨{form(AmI)},
    {form([-u for u in AmI])}⟩

def mom (i : ℕ) : Z :=
  ⟨{form(BmI,5)},
    {form([-u for u in BmI],5)}⟩

theorem scaleR_pos : 0 < (scaleR:ℝ) := by norm_num [scaleR]
theorem den_pos : 0 < (denom:ℝ) := by norm_num [denom]

theorem exact_mass : Totals (q profile.p) (fun i => (cap i).val / denom) := by
  refine Totals.replace (g:=q profile.p) (f:=rawQ) ?_ (q_cont profile.cp) q_trial
  have h := {deriv(q).replace('weak_monomial','monomial_total')}
  convert h using 1
  · ext t
    simp only [rawQ,weightPoly,trial]
    ring
  · ext i
    simp only [cap,Z.val,denom,T]
    push_cast
    ring

theorem exact_first : Totals (fun t => t*q profile.p t) (fun i => (mom i).val / denom) := by
  refine Totals.replace (g:=fun t => t*q profile.p t) (f:=fun t => t*rawQ t) ?_
    (continuous_id.mul (q_cont profile.cp)) (fun t ht => congrArg (t*·) (q_trial t ht))
  have h := {deriv([0]+q).replace('weak_monomial','monomial_total')}
  convert h using 1
  · ext t
    simp only [rawQ,weightPoly,trial]
    ring
  · ext i
    simp only [mom,Z.val,denom,T]
    push_cast
    ring

end Impact.Gap.Panels
"""
if __name__=='__main__':Path('Impact/Gap/Totals.lean').write_text(generate())
