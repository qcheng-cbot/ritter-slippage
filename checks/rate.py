"""Independent finite stress tests for Appendix H. Python standard library.
These numerical checks are supplementary. The universal results use Lean."""
from itertools import product
from math import copysign, fsum, isclose, sqrt
from random import Random

assert __debug__
rng = Random(230418)
def check(x,y,tol=5e-10):
    assert isclose(x,y,rel_tol=tol,abs_tol=tol), (x,y)
def root(x):
    return copysign(sqrt(abs(x)), x)
def K(x):
    assert x
    return abs(x)**(-0.25)
def P(x):
    return copysign(4/3*abs(x)**0.75,x)
def bump(y):
    return (2*P(y)-P(y+1)-P(y-1))/y
def profile(h,x):
    return bump(abs(x)/h)/h

def simpson(f,n=2048):
    return fsum(f(i/n)*(1 if i==0 or i==n else 4 if i%2 else 2)
                for i in range(n+1))/(3*n)
def band(x,a,b):
    # Integrate in the original h variable. Desingularize the interior
    # point h=|x| by a fourth power, independently on the two sides.
    x=abs(x)
    def term(h,d):
        return h**(-1.75)*(2*K(x)-K(x+h)-K(d))
    if a <= x <= b:
        def side(u):
            if u==0:
                return 0
            def f(t):
                if not t:
                    return 0
                d=u*t**4
                return term(x+d,d)*4*abs(u)*t**3
            return simpson(f)
        return side(a-x)+side(b-x)
    return (b-a)*simpson(lambda t: term(a+(b-a)*t,a+(b-a)*t-x))

for h in (2**(j/32) for j in range(-600,601)):
    if h<=0.5:
        assert abs(bump(h))<=5*K(h)
    if h>=2:
        assert abs(bump(h))<=2*2**0.25*h**(-1.25)
for a,b in ((0.05,0.6),(0.4,1.),(0.3,0.3),(0.125,3.)):
    for x in (a/2,a,(3*a+b)/4,(a+b)/2,b,2*b):
        for sign in (1,-1):
            check(band(sign*x,a,b),profile(a,x)-profile(b,x),5e-8)

gamma=2*(2**0.25-1)
def tent(z,r):
    return max(r-z,0)
def adjacent(x,r):
    return max(0,min(0,x-r)-max(-r,x-2*r))
for x in (-1.,-0.01,0.,0.125,1.,6.2):
    for r in (2**(j/12) for j in range(-90,91)):
        check(adjacent(x,r),tent(abs(x-r),r))
        check(adjacent(x,r),2*tent(x/2,r)-2*tent(x,r) if x>0 else 0.)
    if x>0:
        # Direct split at r=x. For the tail put r=x/t^4.
        first=x/2*simpson(lambda t: (x*(1+t)/2)**(-2.25)*adjacent(x,x*(1+t)/2))
        rest=simpson(lambda t: 4*x**(-0.25)*t**4)
        check(first+rest,16/5*gamma*K(x))

def cells(v):
    n=len(v)
    return [(i/n,(i+1)/n,u) for i,u in enumerate(v) if u]
def amount(C,x,y):
    return fsum(u*max(0,min(b,y)-max(a,x)) for a,b,u in C)
def integrals(C,r):
    # Exact integration formula for the square of a linear interpolant
    # on each segment where the box has no moving endpoint event.
    d=sorted({x+u for a,b,v in C for x in (a,b) for u in (-2*r,-r,0)})
    m=[amount(C,t,t+r)/r for t in d]
    e=[amount(C,t+r,t+2*r)/r-z for t,z in zip(d,m)]
    def sq(y):
        return fsum((b-a)*(p*p+p*q+q*q)/3 for a,b,p,q in zip(d,d[1:],y,y[1:]))
    def mag(p,q):
        if p*q<0:
            return (p*p+q*q)/(2*(abs(p)+abs(q)))
        return (abs(p)+abs(q))/2
    return sq(m),sq(e),fsum((b-a)*mag(p,q) for a,b,p,q in zip(d,d[1:],m,m[1:]))
def insert(C,h,c):
    D=[]
    for a,b,x in C:
        if a<c:
            D.append((a/(1+h),min(b,c)/(1+h),x))
        if b>c:
            D.append(((max(a,c)+h)/(1+h),(b+h)/(1+h),x))
    return D
def bilinear(C,D):
    def F(t):
        return (16/21)*max(t,0)**1.75
    return fsum(x*y*(F(b-u)-F(b-v)-F(a-u)+F(a-v))
                for a,b,x in C for u,v,y in D)
def driven(C):
    return [(a,b,root(x)) for a,b,x in C]
def clip(C,l,u):
    return [(max(l,a),min(b,u),x) for a,b,x in C if a<u and b>l]
def shifted(C,h):
    return [(a-h,b-h,x) for a,b,x in C]+[(a,b,-x) for a,b,x in C]
def diff(C,D):
    return C+[(a,b,-x) for a,b,x in D]
for _ in range(64):
    n=rng.randint(3,18)
    v=[rng.randint(-12,12) for _ in range(n-1)]
    v.append(-sum(v))
    C=cells(v)
    r=rng.uniform(0.001,0.12)
    a,b,c=integrals(C,r)
    check(4*(a-integrals(C,2*r)[0]),b)
    w=[x>0 for x in v if x]
    m=1+sum(x!=y for x,y in zip(w,w[1:]))
    vol=sum(map(abs,v))/n
    assert vol-max(map(abs,v))*m*r-1e-8<=c<=vol+1e-8
    h,l,u=r,rng.uniform(0.15,0.5),rng.uniform(0.5,0.95)
    A,B=insert(C,h,l),insert(C,h,u)
    for D in (A,B):
        check(amount(D,0,1),0)
        err=(1+h)**1.75*bilinear(D,driven(D))-bilinear(C,driven(C))
        assert abs(err)<=max(map(abs,v))**1.5*4*h/3+1e-8
    X=clip(C,l,u)
    check((1+h)**1.75*bilinear(diff(A,B),diff(driven(A),driven(B))),
          bilinear(shifted(X,h),shifted(driven(X),h)),2e-8)

for a,b in ((0.01,15.),(1.,1.),(4.,0.23),(0.5,2.5)):
    k=(a+b)/(a*a+b*b)
    d=a-k*a*a
    check(d,-b+k*b*b)
    for x in (0.,a*a,-b*b,512.,-512.,*(rng.uniform(-512,512) for _ in range(192))):
        r=a if x>=0 else b
        y=sqrt(abs(x))
        check((root(x)-d-k*x)**2,(r*(1-k*(y+r)))**2*(1-y/r)**2)
for n in range(1,8):
    for v in product((-1,0,1),repeat=n):
        # Every greedy prefix label is one-sided after suppression
        # of its final point. Exercise repeated letters and zeros.
        for m in (1,2,3,4):
            for word in product((-1,1),repeat=m):
                groups=[[] for _ in range(m)]
                j=0
                for x in v:
                    if j==m:
                        break
                    groups[j].append(x)
                    j+=(x==word[j])
                if j<m:
                    assert all(all(x*word[i]<=0 for x in g[:-1]) for i,g in enumerate(groups))
        if not any(v):
            continue
        r=0.317/n
        z=[i/n for i in range(1,n+1)]
        C=cells(v)
        q=[]
        for i in range(6*n):
            t=(i+0.5)/(6*n)
            gate=min(1,max(0,min(abs(t-b)/r-1 for b in z)))
            x=gate*amount(C,t-r/2,t+r/2)/r
            q.append(x)
        p=fsum(q)/fsum(map(abs,q))
        w=[x-p*abs(x) for x in q]
        check(fsum(w),0.)
        assert all(x*v[i//6]>=-1e-12 for i,x in enumerate(w))
for M in range(2,10001):
    assert 2*(4/3)*(2/(M//2))**0.75<=11*M**(-0.75)
print("All switching-rate checks passed.")
