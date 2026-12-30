"""Independent checks of finite identities. Only the Python standard library.

Every measure below uses the full cell width, including at clipped ends,
unless explicitly designated as clipped.  A dictionary keyed by j denotes
a formal rational linear combination of P(j) = 16 j^(7/4) / 21 for j > 0.
The dyadic change of variables is kept symbolic, so (for example)
rho P(j) = P(2*j)/4.  No numerical quadrature is used.
"""
from fractions import Fraction as F
from functools import cache
from math import isqrt
from random import Random

if not __debug__:
    raise SystemExit("Use a Python interpreter with assertions enabled.")

def lin(*items):
    out = {}
    for c, d in items:
        for j, v in d.items():
            out[j] = out.get(j, 0) + c * v
    return {j:v for j,v in out.items() if v}

def primitive(j):
    return {j: F(1)} if j > 0 else {}

def rho(v):
    return {2*j: c/4 for j,c in v.items()}

@cache
def w(j):
    return lin((1,primitive(j+1)), (-2,primitive(j)), (1,primitive(j-1)))

@cache
def a(j):
    if j % 2:
        return lin((F(1,2),w(j)))
    return lin((F(1,8),w(j-1)),(F(1,4),w(j)),(F(1,8),w(j+1)))

@cache
def d(j):
    return lin((1,a(j-1)),(-2,a(j)),(1,a(j+1)))

@cache
def bounds(j):
    if j <= 0:
        return F(0), F(0)
    m = 10**27
    k = isqrt(isqrt(j**7 * m**4))
    assert k**4 <= j**7*m**4 < (k+1)**4
    return F(16*k,21*m), F(16*(k+1),21*m)

def lo(v):
    return sum(c * bounds(j)[c<0] for j,c in v.items())

def hi(v):
    return -lo(lin((-1,v)))

def lags():
    assert hi(d(1)) < 0 and lo(lin((1,d(1)),(1,d(-1)))) > 0
    assert lo(w(1)) > hi(w(0)) > 0
    for j in range(-18,2049):
        k,r = divmod(j,2)
        c = w(k) if not r else lin((F(1,2),w(k)),(F(1,2),w(k+1)))
        assert d(j) == lin((1,rho(c)),(-1,w(j)))
        if j < -1:
            assert not d(j)
        if j >= 2:
            assert lo(d(j)) > 0 and lo(w(j-1)) > hi(w(j))
    for n in (1,2,3,4,5,6,9,15,16,17,31,63,66,1023,2048):
        total = lin(*((1,d(j)) for j in range(-1,n+1)))
        moment = lin(*((j,d(j)) for j in range(2,n+1)))
        assert total == lin((1,a(n+1)),(-1,a(n)))
        assert moment == lin((2,a(1)),(-1,a(2)),(-(n+1),a(n)),(n,a(n+1)))
        assert -F(2,n) <= lo(total) <= hi(total) <= 0
        assert 0 <= lo(moment) <= hi(moment) <= 2
    print("2067 lag identities and 15 tail checks passed. D(1) is strictly negative.")

def det(p,q,r):
    x,z = p
    y,b = q
    u,v = r
    return (x-y)*(v-b)-(z-b)*(u-y)

def sample(xs,i,h,offset):
    # Integration of unit time ticks on a cell, zero beyond the horizon.
    left = max(0,i*h-offset)
    right = min(len(xs),(i+1)*h-offset)
    if right <= left:
        return F(0),F(0)
    return tuple(F(sum(v[k] for v in xs[left:right]),h) for k in (0,1))

def project(xs,h,offset):
    n,r = divmod(len(xs),h)
    assert r == 0 and 0 <= offset < h
    return {i:sample(xs,i,h,offset) for i in range(n+1)}

def direct(xs,h,offset,clip):
    # Unscaled lengths in integers. Coefficients include the actual mean
    # densities on each interval. This routine has no lag or pair formula.
    edges = []
    for i in range(len(xs)//h+1):
        l,u = i*h-offset,(i+1)*h-offset
        if clip:
            l,u = max(l,0),min(u,len(xs))
        if l >= u:
            continue
        p = tuple(F(sum(t[k] for t in xs[max(0,l):min(u,len(xs))]),u-l) for k in (0,1))
        edges.append((l,u,p))
    for k in (0,1):
        assert sum((u-l)*v[k] for l,u,v in edges) == sum(t[k] for t in xs)
    return lin(*((x[0]*z[1],lin((1,primitive(u-a0)),(-1,primitive(l-a0)),
                                 (-1,primitive(u-b)),(1,primitive(l-b))))
                 for l,u,x in edges for a0,b,z in edges))

def run(n,h,offset,xs):
    # The fine horizon has 2*n cells.
    pts = project(xs,h,offset)
    p = lambda i:pts.get(i,(0,0))
    def R(j):
        return sum(p(i+j)[0]*p(i)[1] for i in pts)
    def H(j):
        return R(j)-R(-j)
    for j in range(1,2*n+3):
        ids = range(-2*j,2*n+1)
        assert sum(det(p(i),p(i+j),p(i+2*j)) for i in ids) == 2*H(j)-H(2*j)
        assert sum((p(i+j)[0]-p(i)[0])*(p(i)[1]-p(i+j)[1]) for i in ids) == R(j)+R(-j)-2*R(0)
    fine = direct(xs,h,offset,False)
    assert fine == lin(*((R(j),{h*i:c for i,c in w(j).items()}) for j in range(2*n+1)))
    coarse = []
    for s in (0,1):
        a0 = offset + s*h
        large = project(xs,2*h,a0)
        for i in large:
            assert large[i] == tuple((p(2*i-s)[k]+p(2*i+1-s)[k])/2 for k in (0,1))
        coarse.append(direct(xs,2*h,a0,False))
        clipped = direct(xs,2*h,a0,True)
        if a0 == 0:
            assert clipped == coarse[-1]
        # Outward fourth-root test on the unnormalized time axis.
        delta = lin((1,coarse[-1]),(-1,clipped))
        assert max(hi(delta),-lo(delta)) < 80000000 * bounds(2*h)[0] * F(21,16)
    rhs = lin(*((2*R(j),{h*i:c for i,c in d(j).items()}) for j in range(-1,2*n+1)))
    assert rhs == lin((1,coarse[0]),(1,coarse[1]),(-2,fine))

def split_checks():
    # Use P(j) as a formal symbol. All half-cell weights in a block
    # have the same unit (h/2)^(7/4), hence the multiplier 4*rho.
    prefix = {}
    for j in range(-16,2049):
        pairs = {(r,s): w(2*j+r-s) for r in (0,1) for s in (0,1)}
        A = lin(*((1,q) for q in pairs.values()))
        B = lin(*((2*r-1,q) for (r,s),q in pairs.items()))
        C = lin(*((2*s-1,q) for (r,s),q in pairs.items()))
        assert A == lin((4,rho(w(j))))
        assert B == lin((1,w(2*j+1)),(-1,w(2*j-1)))
        assert C == lin((-1,B))
        prefix = lin((1,prefix),(1,B))
        assert prefix == w(2*j+1)
        if j > 0:
            assert hi(B) < 0
        if j == 0:
            assert lo(B) > 0
        if j < 0:
            assert not A and not B

    # Pythagorean parametrization keeps the square root exact.
    rng = Random(16724)
    for _ in range(400):
        a = F(rng.randint(1,9),32)
        h,c = 2*a/(1+a*a), (1-a*a)/(1+a*a)
        assert c*c + h*h == 1 and 0 < h < c < 1
        ai,aj = (rng.choice((F(0),h)) for k in range(2))
        ci,cj = (c if u else F(1) for u in (ai,aj))
        x,z = (F(rng.randint(-M,M)) for M in (10**8,10**4))
        dx,dz,ez = 2*ci*ai*x, aj*z, (cj-1)*z
        assert sum((ci+t*ai)**2 for t in (-1,1)) == 2
        assert sum((ci+t*ai)**4 for t in (-1,1)) == 2+8*ci**2*ai**2
        for b in (-1,1):
            xb = x*(ci+b*ai)**2
            assert xb == x + b*dx
            for d0 in (-1,1):
                zd = z*(cj+d0*aj)
                assert zd == z + d0*dz + ez
                err = xb*zd - x*z - b*dx*z - x*d0*dz
                assert err == b*dx*d0*dz + xb*ez
                assert abs(err) <= 10**13*h*aj

    # Test the possible incomplete cell in counting the affected suffix.
    for n in range(1,60):
        h = F(1,n)
        for m in range(1,n+1):
            for cut in (m*h,(m+F(1,5))*h,(m+F(4,5))*h):
                if h <= cut <= 1:
                    assert cut/2 <= sum(h for i in range(n) if (n-i)*h <= cut) <= cut
    assert F(1,10**680)**3/2 == F(1,2*10**2040)
    print("2065 exact split-kernel checks and 1600 rational two-cell perturbations passed.")
    print("Suffix count checked at and between nodes up to n = 59.")

def check():
    split_checks()
    lags()
    rng = Random(4189)
    count = 0
    for n in (1,2,3,5,8,11):
        for h in (1,2,3,5):
            def data(i):
                return (rng.randrange(-1200,1201),rng.randrange(-1200,1201))
            xs = [data(i) for i in range(2*n*h)]
            for offset in range(h):
                run(n,h,offset,xs)
                count += 1
    for n in (1,3):
        for xs in [[(0,0)]*(8*n),[(12,-5)]*(8*n),[(8,1)]+[(0,0)]*(8*n-2)+[(-4,7)]]:
            for off in (0,1,3):
                run(n,4,off,xs)
                count += 1
    for k in range(200):
        m = min(16**k,4**(k+19))
        assert m == (16**k if k <= 19 else 4**(k+19))
        assert isqrt(m)**2 == m
        if k > 19:
            assert F(198000000000000001,isqrt(m)**3) + F(1,3*8**k) < F(4,8**k)
    print(count, "tests of both alignments, lag cancellation, conservation and clipping passed.")
    print("200 rational checks of the cell schedule passed.")

if __name__ == "__main__":
    check()
