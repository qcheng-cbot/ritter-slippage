"""Evaluate the two profiles on a homogeneous interval in fourth-root time."""
from bands import *

def expression(v,hint):
    n,q=('hn','hq') if hint else ('n','q')
    d=len(v)-1
    def term(i,c):
        return f'((({n}.pow {i}).mul ({q}.pow {d-i})).sc ({c}))'
    s=term(0,v[0])
    for i,c in enumerate(v[1:],1):s=f'({s}.add\n    {term(i,c)})'
    return s

def proof(name,orig,v):
    m=4*(len(v)-1)
    return f'''def {name} (n q : Packed) :=
  {expression(v,False)}

theorem {name}_ok {{k : ℕ}} {{u v t s : ℝ}} {{n q : Packed}}
    (hn : Holds k u v 4 n (s^4*t)) (hq : Holds k u v 4 q (s^4*(1-t))) :
    Holds k u v {m} ({name} n q) (s^{m}*{UNIT}*{orig} t) := by
  have h := {expression(v,True)}
  convert h using 1
  unfold {orig}
  push_cast
  ring

'''
def generate():
    return '''import Impact.Rank.Coords
/-! Exact homogeneous profile calculations in fourth-root time. -/
noncomputable section
namespace Impact.Rank
open Gap Gap.Panels Packed

def Packed.sc (a : ℤ) (p : Packed) := (coeff a).mul p

theorem Packed.Holds.sc {k d : ℕ} {u v x : ℝ} {p : Packed}
    (h : Holds k u v d p x) (a : ℤ) : Holds k u v d (p.sc a) (a*x) := by
  simpa only [Nat.zero_add] using (Holds.cn k u v a).mul h

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
'''+proof("shape","baseline",bernform(p))+proof("elevation","weightPoly",bernform(bent))+'''end Impact.Rank
'''
if __name__=='__main__':Path("Impact/Rank/Forms.lean").write_text(generate())
