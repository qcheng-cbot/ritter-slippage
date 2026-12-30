from bands import *

def Zval(i):return '⟨'+str(max(i,0))+','+str(max(0,-i))+'⟩'
def poly(v):return '[\n    '+',\n    '.join(map(Zval,v))+']'
def fn(v,t='t'):
    return ' + '.join(f'({x})*{t}^{i}' for i,x in enumerate(v))
def deriv(v):
    s = f'((weak_monomial 0).scale ({v[0]}))'
    for i,x in enumerate(v[1:],1):
        s=f'({s}.add\n    ((weak_monomial {i}).scale ({x})))'
    return s
def generate():
    return f"""import Impact.Gap.Monomial
import Impact.Gap.Pieces
/-! A polynomial profile and its exactly scaled integer encoding. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace Impact.Gap.Panels

set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 18000

def trial (t : ℝ) := {fn(p)}
def forward (t : ℝ) := {fn(f)}
def backward (t : ℝ) :=
  {fn(g)}

def model : Code where
  P := {poly(P)}
  Q := {poly(Q)}
  F := {poly(FP)}
  G := {poly(G)}
  D := {D}

theorem as_base : trial = baseline := by ext t; unfold trial baseline; ring

theorem trial_pos : ∀ t ∈ unit.closed, 0 < trial t := by rw [as_base]; exact baseline_pos

theorem weight_trial (t : ℝ) (ht : t ∈ unit.closed) :
    amp t*trial t^2 = weightPoly t := by rw [as_base];exact amp_mul t ht

def rawQ (t : ℝ) := weightPoly t*trial t^3

theorem q_trial (t : ℝ) (ht : t ∈ unit.closed) : q trial t = rawQ t := by
  rw [q,rawQ,←weight_trial t ht];ring

theorem trial_left : Weak (leftP trial) (fun t => ell t*forward t) := by
  have h := {deriv(p3)}
  convert h using 1 <;> ext t <;> simp only [leftP,trial,forward,coeff] <;> push_cast <;> ring

theorem trial_right : Weak (flip (q trial)) (flip (fun t => ell (1-t)*backward t)) := by
  have e : ∀ t ∈ unit.closed, flip (q trial) t = flip rawQ t := by
    intro t ht
    change t ∈ Icc (0:ℝ) 1 at ht
    exact q_trial _ (show 1-t ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  refine Weak.replace ?_ (by unfold flip trial;fun_prop) e
  have h := {deriv(flip(q))}
  convert h using 1 <;> ext t <;> simp only [flip,rawQ,weightPoly,trial,backward,sub_sub_cancel,coeff] <;>
    push_cast <;> ring

def profile : Profile model where
  p := trial
  f := forward
  g := backward
  den := by norm_num [model]
  ep := by intro t ht; rw [weight_trial t ht]; norm_num [model,Poly.ev,Z.val,M,S,T,trial,weightPoly];ring
  eq := by
    intro t ht
    rw [show amp t^2*trial t^5 = (amp t*trial t^2)^2*trial t by ring,weight_trial t ht]
    norm_num [model,Poly.ev,Z.val,M,S,T,trial,weightPoly];ring
  ef := by
    intro t ht
    rw [mul_assoc ((175:ℝ)/4*forward t) (amp t),weight_trial t ht]
    norm_num [model,Poly.ev,Z.val,M,S,T,trial,forward,weightPoly];ring
  eg := by intro; norm_num [model,Poly.ev,Z.val,M,S,T,backward];ring
  pos := trial_pos
  cp := by unfold trial;fun_prop
  left := trial_left
  right := trial_right

end Impact.Gap.Panels
"""
if __name__=='__main__':Path('Impact/Gap/Trial.lean').write_text(generate())
