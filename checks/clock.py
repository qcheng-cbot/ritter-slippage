"""Independent checks of the first variation and terminal scalar formulas.

The controls here need not be optimal. A centered difference of the cost
after changing both lengths and root speeds is compared with a formula
obtained by integration by parts at a mesh cut. Quadratic identities
are also tested in exact rational arithmetic.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from random import Random

assert __debug__
getcontext().prec = 76
rng = Random(458173)

def P(x):
    return 16 * x * x.sqrt().sqrt()**3 / 21 if x > 0 else D(0)

def A(x):
    return 4 * x.sqrt().sqrt()**3 / 3 if x > 0 else D(0)

def pair(t, i, j):
    a, b, l, r = t[i], t[i+1], t[j], t[j+1]
    return P(b-l) - P(a-l) - P(b-r) + P(a-r)

def weighted(t, i, j, k):
    """Integral of (min(t,c)-min(u,c))/(t-u) times the causal kernel."""
    w = pair(t, i, j)
    if i < k:
        return w
    if j >= k:
        return D(0)
    a, b, l, r, c = t[i], t[i+1], t[j], t[j+1], t[k]
    def edge(u):
        return (c-u) * (A(b-u) - A(a-u))
    x = 4 * (w + edge(r) - edge(l))
    assert 0 <= x <= w
    return x

def exercise(n):
    t = [D(u)/128 for u in [0] + sorted(rng.sample(range(1,128),n-1)) + [128]]
    side = [(D(rng.randrange(19))/8,D(rng.randrange(19))/8,D(rng.randrange(9))/8)
            for _ in range(n)]
    s = D(rng.randrange(15,45))/1000
    def moment(power, signed):
        return [f*a**power + signed*(1-f)*b**power for a,b,f in side]
    x, z, a = moment(2,-1), moment(1,-1), moment(4,1)
    k = rng.randrange(n+1)
    c = t[k]
    d = [D(i<k)-c for i in range(n)]
    def cost(e):
        times = [u+e*(min(u,c)-c*u) for u in t]
        assert times[0] == 0 and times[n] == 1
        impact = budget = net = D(0)
        for i,(u,v,f) in enumerate(side):
            length = times[i+1] - times[i]
            scale = ((t[i+1]-t[i])/length).sqrt()
            u *= scale
            v *= scale
            xx = f*u**2 - (1-f)*v**2
            net += xx*length
            budget += length * (f*(u**4+u**2) + (1-f)*(v**4+v**2))
            for j in range(i+1):
                m, b, share = side[j]
                y = ((t[j+1]-t[j])/(times[j+1]-times[j])).sqrt()
                zz = share*m*y - (1-share)*b*y
                impact += xx*zz*pair(times,i,j)
        return impact+s*budget,net
    eps = D("1e-17")
    plus, va = cost(eps)
    minus, vb = cost(-eps)
    assert abs(va-vb) < D("1e-68")
    numeric = (plus-minus)/(2*eps)
    calc = -s*sum(d[j]*a[j]*(t[j+1]-t[j]) for j in range(n))
    for i in range(n):
        for j in range(i+1):
            calc += x[i]*z[j]*((d[j]/2+c/4)*pair(t,i,j)-weighted(t,i,j,k)/4)
    return abs(numeric-calc)

def scalar():
    def v(x):
        return x*abs(x)
    n=0
    for r0 in range(-17,18):
        if r0 == 0:
            continue
        r = F(r0,7)
        s = F(3,110)
        y = (-1 if r>0 else 1)*s*(1+2*r**2)
        def H(x):
            return s*(x**4+x**2)+y*v(x)
        assert H(r) == -s*r**4
        for j in range(-31,32):
            x = F(j,11)
            gap = H(x)-H(r)-s*(v(x)-v(r))**2
            assert gap == (2*s*x**2 if x*r < 0 else 0)
            assert abs(r)*abs(x-r) <= 2*abs(v(x)-v(r))
            if x*r > 0:
                assert (v(r)-v(x))*r/(abs(r)*(abs(r)+abs(x))) == abs(r)-abs(x)
            n+=1
    return n

def main():
    errors = [exercise(n) for n in range(2,13) for _ in range(9)]
    assert max(errors)<D("1e-30")
    print(len(errors), "time changes, largest numerical derivative discrepancy", f"{max(errors):.3e}")
    print(scalar(), "exact terminal comparisons")
    print("All time-change checks passed.")

if __name__=="__main__":
    main()
