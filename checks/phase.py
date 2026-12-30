"""Independent tests for the interior structure.

The rational price problems have two equal global minima by a direct
factorization. None of these local problems is presumed to be an optimal
global schedule. The kernel stress test uses high precision decimals.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import isqrt
from random import Random

assert __debug__
getcontext().prec = 104
rng = Random(813093)

def twin(k):
    """k = b/a, s = 1, scale all root levels by a and prices by a^2."""
    assert k > 2 and (k-2)**2 > 3
    A = 2*k/((1+k*k-4*k)*(1+k*k))
    S = A*(1+k*k)
    q = 2*(1-k)*S
    y = -1-2*A-q/2
    p = k*k/(1+k*k)
    assert A > 0 and q < 0 and y > 0
    assert p == (1-p)*k*k
    assert 4*p-2 > 0 and (4*p-2)**2 > 3
    assert k*k-7 > 0 and (k*k-7)**2 > 48
    assert (S-4*k*A)*S == 2*k*A
    def price(x):
        return A*x**4+x**2+x*abs(x)*y+q*x
    def derivative(x):
        return 4*A*x**3+2*x+2*abs(x)*y+q
    assert derivative(1) == derivative(-k) == 0
    assert price(1) == price(-k) < 0
    for sign, level in ((1,F(1)),(-1,k)):
        j = sign*y+1
        # The quadratic cofactor has a strictly positive constant term
        # and nonnegative other coefficients on the positive ray.
        assert 3*A*level**2+j > 0
        # Compare all polynomial coefficients, low degrees first.
        product = [F(0)]*5
        for i,u in enumerate((level**2,-2*level,1)):
            for j0,v in enumerate((3*A*level**2+j,2*A*level,A)):
                product[i+j0] += u*v
        assert product == [-price(1),sign*q,j,0,A]
    return p

def local_problems():
    ks = [2+F(1+isqrt(3*10**(2*n)),10**n) for n in range(1,41)]
    ks += [F(4)+F(rng.randrange(10**5),rng.randrange(1,1000)) for _ in range(270)]
    ks += [F(10**n) for n in (1,3,8,30,50)]
    ps = [twin(k) for k in ks]
    lo = D(1)/2+D(3).sqrt()/4
    delta = D(min(ps).numerator)/D(min(ps).denominator)-lo
    assert 0 < delta < D('1e-40')
    assert twin(F(4)) == F(16,17)
    print(f"{len(ks)} exact two-minimum problems. Nearest share above the barrier by {delta:.6g}.")

def kernel(x):
    return 1/x.sqrt().sqrt() if x > 0 else D(0)

def rad(x):
    return abs(x).sqrt().sqrt()**3

def second():
    worst, count = D(0), 0
    lags = [D(10)**n for n in (-22,-7,-1,0,14)]
    sites = [D(n)/32 for n in range(-72,81)]
    for n in (1,3,8,15,24,38):
        d = D(10)**(-n)
        sites += [e+d for e in (-1,0,1)] + [e-d for e in (-1,0,1)] + [1/d]
    for h in lags:
        for t in sites:
            x = h*t
            l,m,r = map(kernel,(x-h,x,x+h))
            left = abs(l-2*m+r)*rad(x)
            right = (abs(m-l)+abs(r-m))*rad(h)
            assert left <= 2*right
            if right:
                worst = max(worst,left/right)
            count += 1
    print(f"{count} weighted second differences, peak ratio {worst:.12g} with allowance 2.")

def double():
    n = 0
    for m in (2,3,5,9,19,43,73):
        for h in (1,2,3,5,11,40,99):
            for _ in range(9):
                def draw(lo,hi):
                    return {i:rng.randrange(lo,hi) for i in range(m)}
                p = draw(0,101)
                b = draw(-150,151)
                c = draw(-150,151)
                def dp(i,u):
                    return p.get(i+u,0)-p.get(i,0)
                def pair(g,u):
                    return sum(v*dp(i,u) for i,v in g.items())
                lhs = pair(c,2*h) - 4*pair(b,h)
                rhs = sum(dp(i,h)*(c.get(i,0)-2*b.get(i,0))+
                          dp(i+h,h)*(c.get(i,0)-2*b.get(i+h,0)) for i in range(-2*h,m))
                assert lhs == rhs
                n += 1
    print(f"{n} exact doubling identities, including shifts past the full support.")

if __name__ == "__main__":
    local_problems()
    second()
    double()
    print("All interior checks passed.")

