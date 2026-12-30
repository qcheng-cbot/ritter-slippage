"""Construct pure-natural-number witnesses from a floating-point candidate.
Only the candidate is floating point. The rounding and checks use integers.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt, lcm
from sys import argv
from itertools import accumulate
def read(fn):
    aa,bb,uu,ww=zip(*([F(x) for x in row.split()] for row in Path(fn).read_text().splitlines() if row.strip()))
    T,R,Q,H=10**8,10**6,10**7,10**18
    t=[0]+[round(x*T/sum(ww)) for x in accumulate(ww)]
    w=[r-l for l,r in zip(t,t[1:])]
    a=[round(R*x) for x in aa]
    b=[round(R*x) for x in bb]
    u=[F(round(Q*x),Q) for x in uu]
    x=[p*c*c-(1-p)*d*d for p,c,d in zip(u,a,b)]
    k=max(range(len(x)),key=lambda i: min(u[i],1-u[i])*w[i]*(a[i]**2+b[i]**2))
    u[k]-=sum(v*d for v,d in zip(w,x))/(w[k]*(a[k]**2+b[k]**2))
    M=lcm(*(z.denominator for z in u))
    L=list(zip(t,t[1:],[int(z*M) for z in u],a,b))
    assert all(l<r and 0<=z<=M for l,r,z,_,_ in L) and t[-1]==T
    return (T,R,M,H),L
def verify(params,L):
    T,R,M,H=params
    def q(x):
        u=max(x,0)**7*(16*H)**4
        v=21**4*T**7
        n=isqrt(isqrt(u//v))
        assert n**4*v<=u<(n+1)**4*v
        return n
    bal=cost=J=0;rows=[];boxes=[]
    for l,r,f,a,b in L:
        g=M-f
        xp=f*a*a;xm=g*b*b
        bal+=(r-l)*(xp-xm)
        cost+=(r-l)*(f*a**4+g*b**4+R*R*(xp+xm))
        hi=lo=0;qs=[]
        for u,v,p,c,d in L:
            zp=p*c;zm=(M-p)*d
            same=xp*zp+xm*zm
            opp=xp*zm+xm*zp
            A,B,C,D=q(r-u),q(r-v),q(l-u),q(l-v)
            hi+=(A+D+2)*same+(B+C+2)*opp
            lo+=(B+C)*same+(A+D)*opp
            qs.append((A,B,C,D))
        J+=hi-lo
        rows.append((l,r,f,a,b,max(hi-lo,0),max(lo-hi,0)))
        boxes.append(qs)
    assert bal==0
    score=F(-J*T*R,H*M*cost)
    return rows,boxes,score
def mklist(xs):return '['+',\n '.join(xs)+']'
def obj(xs):return '⟨'+','.join(map(str,xs))+'⟩'
def generate(fn,goal=None,full=False):
    sc,L=read(fn)
    rows,boxes,score=verify(sc,L)
    if goal is None: goal=F(int(score*10**9),10**9)
    print(fn,len(L),sc,float(score),goal)
    assert score>goal
    pre=f"""import Impact.{"Certificate" if full else "Checker"}
namespace Impact.Witness
open Cert
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def sc : Scale := {obj((*sc,*['by decide']*4))}
def rates : List Rate := {mklist(map(obj,rows))}
"""
    codes=''.join(f'def q{i} : List Box := '+mklist(map(obj,q))+'\n' for i,q in enumerate(boxes))
    end=f"""def boxes := [{','.join('q'+str(i) for i in range(len(boxes)))}]
theorem verified : verify sc rates {goal.numerator} {goal.denominator} boxes = true := by decide +kernel
"""
    if full:
        end+=f"""theorem lower : ({goal.numerator}:ℝ) / {goal.denominator} < threshold :=
  verify_sound sc rates {goal.numerator} {goal.denominator} boxes verified
#print axioms lower
"""
    return pre+codes+end+'end Impact.Witness\n'
if __name__=="__main__":
    Path(argv[2]).write_text(generate(argv[1],F(argv[3]) if len(argv)>3 else None,len(argv)>4))

