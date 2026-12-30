"""Time profile and positivity certificates."""
from bands import *
from profilegen import fn,poly

def positive(name, v):
    N=4096
    u=add(v,[-F(1,1000)])
    n=len(v)-1
    D=UNIT*N**n*2**n
    a=[to_int(c*D/(2*N)**i) for i,c in enumerate(shift(u))]
    def tail(x):return x[1:] if x.startswith('[') else x
    out=f'def {name} (t : ℝ) : ℝ := {fn(v)}\n'
    out+=f'@[fun_prop] theorem {name}_cont : Continuous {name} := by unfold {name};fun_prop\n\n'
    for key,sgn in [('L',-1),('R',1)]:
        b=[c*sgn**i for i,c in enumerate(a)]
        def split0(l,r):
            if lower(M+l,M+r,b)>=0:return []
            m=(l+r)//2
            assert l<m<r
            return split0(l,m)+[m]+split0(m,r)
        cuts=split0(0,N)
        tag=name+key
        out+=f'''private def {tag} : Poly := {poly(b)}

private theorem {tag}ok (t : ℝ) (h : 0 ≤ ({sgn}:ℝ)*(2*t-1))
    (k : ({sgn}:ℝ)*(2*t-1) ≤ 1) : 0 < {name} t := by
  have hh : Poly.checkList {tag} 0 {str(cuts)} {N} = true := by decide +kernel
  have hl : (↑(0:ℕ):ℝ) ≤ {N}*({sgn}*(2*t-1)) := by push_cast; linarith
  have hr : {N}*({sgn}*(2*t-1)) ≤ (↑({N}:ℕ):ℝ) := by push_cast;linarith
  have hu : Poly.ev {tag} ({N}*({sgn}*(2*t-1))) =
      {D}*({name} t - 1/1000) := by
    norm_num [{tag},Poly.ev,Z.val,{name}]
    ring
  have hp := Poly.list_sound hl hr hh
  rw [hu] at hp
  linarith

'''
    return out+f'''theorem {name}_pos (t : ℝ) (ht : t ∈ unit.closed) : 0 < {name} t := by
  change t ∈ Icc (0:ℝ) 1 at ht
  rcases le_total (2*t) 1 with h|h
  · exact {name}Lok t (by linarith) (by linarith [ht.1])
  exact {name}Rok t (by linarith) (by linarith [ht.2])

'''
def generate():
    return '''import Impact.Gap.Powers
import Impact.Gap.Poly
/-! Positive polynomial weights, extended by clamping to the unit interval. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap

set_option maxHeartbeats 18000000
set_option maxRecDepth 15000
set_option Elab.async false

'''+positive("baseline",p)+positive("weightPoly",bent)+'''def clamp (t : ℝ) := max 0 (min 1 t)

def amp (t : ℝ) := weightPoly (clamp t)/(baseline (clamp t))^2

theorem clamp_mem (t : ℝ) : clamp t ∈ unit.closed :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem amp_nn (t : ℝ) : 0 ≤ amp t :=
  div_nonneg (weightPoly_pos _ (clamp_mem t)).le (sq_nonneg _)

@[fun_prop] theorem amp_cont : Continuous amp := by
  have hc : Continuous clamp := by unfold clamp;fun_prop
  exact (weightPoly_cont.comp hc).div ((baseline_cont.comp hc).pow 2)
    (fun t => (pow_pos (baseline_pos _ (clamp_mem t)) _).ne')

theorem amp_mul (t : ℝ) (ht : t ∈ unit.closed) :
    amp t * baseline t^2 = weightPoly t := by
  have he : clamp t = t := by
    unfold clamp
    rw [min_eq_right (show t ≤ 1 from ht.2),max_eq_right (show 0 ≤ t from ht.1)]
  rw [amp,he,div_mul_cancel₀ _ (pow_pos (baseline_pos t ht) 2).ne']

end Impact.Gap
'''
if __name__=='__main__':Path("Impact/Gap/Weight.lean").write_text(generate())
