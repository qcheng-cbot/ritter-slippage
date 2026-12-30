"""Exact independent checks for ordinary almost-extremizers."""
from fractions import Fraction as Q
from itertools import product
from random import Random

assert __debug__
rng = Random(871109)

def indicator(x, a, e):
    return int(x > 0 and (1-e)*a < x < (1+e)*a)

def trial(a, b, e, root, scale, sign):
    """Generate raw and reduced signed roots, then test the supporting line."""
    x = sign*root**2
    y = sign*(scale*root)**2
    assert abs(y) <= abs(x) and x*y >= 0
    paid = (e/4)**2
    # Evaluate the two loss squares on the reduced observation only.
    u = scale*root if y > 0 else Q(0)
    v = scale*root if y < 0 else Q(0)
    estimate = 1-(1-u/a)**2 - (1-paid)*(1-v/b)**2
    penalty = (1/a**2+(1-paid)/b**2)*(abs(x)-abs(y))
    hit = indicator(x,a**2,e)
    assert estimate-penalty <= paid*hit
    # Changing units must preserve membership.
    for factor in (a/b, 1/e):
        assert indicator(x*factor,a**2*factor,e) == hit
    # Record counterexamples to omitting the lost-volume penalty.
    return int(estimate > paid*hit)

roots = [Q(1,100),Q(1,3),Q(1),Q(4),Q(10),Q(32),Q(10**5)]
widths = [Q(1,10**10),Q(1,1000),Q(1,17),Q(7,16),Q(3,4),Q(1)]
count = bad = 0
for a,b,e in product(roots,roots,widths):
    for w in [Q(0),a,b,2*a,4*b,a*(1-e),a*(1+e),a*(1+e/4),a*(1-e/4)]:
        for scale,sign in product([Q(0),Q(1,1000),Q(1,2),Q(1)-e/4,Q(1)],[-1,1]):
            bad += trial(a,b,e,w,scale,sign)
            count += 1
    for edge in (1-e,1+e):
        assert not indicator(edge*a*a, a*a, e)
assert bad > 0
print(count, "exact clipped detector trials,",bad,"fail without the penalty")

# Triangulate the local algebra using the root ratio as the free parameter.
def shape(r):
    s = 2*r/(r*r-4*r+1)
    a,b = s/(1+r*r),s*r*r/(1+r*r)
    p = b/s
    m = r*a
    assert m*m == a*b and (a+b-4*m)*(a+b) == 2*m
    assert p*a == (1-p)*b
    return a,b,p

assert shape(Q(4)) == (Q(8,17),Q(128,17),Q(16,17))
for j in range(800):
    r = 4+Q(rng.randint(1,10**6),rng.randint(1,10**6))
    a,b,p = shape(r)
    assert a+b < 8 and b > 16*a and p > Q(16,17)
    tol = Q(1,rng.randint(2,10**5))
    e = min(tol*p,tol*(1-p),p-Q(16,17),(b-16*a)/(b+16*a))/2
    assert p-e > Q(16,17) and 16*(1+e)*a < (1-e)*b
    assert 0 < 2*e < tol
    pos = p-e+e*Q(rng.randrange(1,100),100)
    neg = 1-p-e+e*Q(rng.randrange(1,100),100)
    assert pos+neg <= 1 and pos+neg > 1-tol
    assert abs(pos/p-1) < tol and abs(neg/(1-p)-1) < tol
print("800 rational target pairs and the excluded boundary pair")

# Compare two independent expressions for the fee constraint.
cnt = 0
for j in range(1200):
    K = Q(rng.randint(1,100),rng.randint(1,100))
    c = Q(rng.randrange(24595,29356),10**6)
    left = c*Q(rng.randint(1,200),100)/K
    right = c*Q(rng.randint(1,200),100)*K
    below = left*K*K+right < 2*c*K
    agrees = (left*K*K-right)**2 < 4*(c*c-left*right)*K*K
    assert agrees == below
    cnt += below
assert 0 < cnt < 1200
print("1200 fee tests,",cnt,"strictly inside")
print("All ordinary-bin checks passed.")

