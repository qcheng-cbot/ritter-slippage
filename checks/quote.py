"""Exact rational quick test. Run with five rational or decimal inputs.

python3 checks/quote.py T lambda reference_speed eta sigma

"negative" means existence of a negative expected cost in the model.
"safe" means none exists. No rounding is used in the comparison.
"""
from fractions import Fraction as Q
from math import isqrt
from random import Random
import sys

LOWER = Q("0.02459461718255046")
UPPER = Q("0.02484")

def classify(t,a,u,eta,sigma):
    if min(t,a,u,eta) <= 0:
        return 'invalid'
    if sigma <= 0:
        return 'negative'
    mass = a**4 * u**2 * t**3
    c = (eta*sigma)**2
    if c <= mass * LOWER**4:
        return 'negative'
    if c >= mass * UPPER**4:
        return 'safe'
    return 'unresolved'

def scaled(t,a,u,places=18):
    # Return an outward decimal enclosure of the common threshold.
    if min(t,a,u) <= 0:
        raise ValueError('T, lambda and reference speed must be positive')
    b=10**places
    p=a**4*u**2*t**3*b**4
    def coeff(q):
        x=p*q**4
        y=isqrt(isqrt(x.numerator//x.denominator))
        assert y**4<=x<(y+1)**4
        return y, y+(y**4<x)
    def s(v):
        x,y=divmod(v,b)
        return f'{x}.{y:0{places}d}'
    return s(coeff(LOWER)[0]), s(coeff(UPPER)[1])

def test():
    # Test all comparisons again after making the radicals rational.
    assert UPPER-LOWER == Q("0.00024538281744954")
    assert 4075*(UPPER-LOWER) < 1 < 4076*(UPPER-LOWER)
    assert (Q(".3567")-Q(".02100625"))/(UPPER-LOWER) > 1368
    for w in (LOWER,UPPER):
        assert abs(w-Q(".0247167")) < Q(".004964")*w
        assert abs(w-Q(".02471730859127523"))==Q(".00012269140872477")
    assert Q(".025")-UPPER**2/Q(".025")==Q(".000318976")
    rng=Random(241227)
    def pos():return Q(rng.randint(1,200),rng.randint(1,200))
    for _ in range(500):
        x,a,v,eta=pos(),pos(),pos(),pos()
        t=x**4
        u=v*v
        scale=x**3*a*v
        p,q=scale*LOWER,scale*UPPER
        lo,hi=(Q(k) for k in scaled(t,a,u))
        assert lo<=p and hi>=q and p-lo<Q(1,10**18) and hi-q<Q(1,10**18)
        for cap, expected in [
            (p**2,'negative'), (p**2*Q(99,100),'negative'),
            ((p**2+q**2)/2,'unresolved'),(q**2,'safe'),(q**2*2,'safe'),
            (-1,'negative'), (0,'negative')]:
            assert classify(t,a,u,eta,cap/eta)==expected
        # Verify both structural identities for arbitrary admissible
        # scalar data. These do not prove the existence of any profile.
        dc=scale*pos()
        cost=pos()
        target=cost-dc**2/eta+pos()
        ratio=pos()
        sq=eta*ratio**2-2*dc*ratio+cost
        assert sq==cost-dc**2/eta+eta*(ratio-dc/eta)**2
        assert eta*(cost-target)<dc**2
        gap=pos()
        target=cost+(gap*gap-dc*dc)/eta
        r=(dc+gap)/eta
        assert eta*r*r-2*dc*r+cost==target
    for i in range(1,501):
        def key(k):return Q((i*k+1)%197+1,(i+2*k)%181+1)
        x,a,v,e=map(key,[13,37,71,97])
        w=x**3*a*v
        p=(LOWER*w)**2
        q=(UPPER*w)**2
        kinds=[classify(x**4,a,v**2,e,n/e) for n in [p,p*99/100,(p+q)/2,q,2*q,-1,0]]
        assert ''.join(k.upper()[:1] for k in kinds)=='NNUSSNN'
    print('3500 matching input cases for Parity.lean passed.')
    fee=Q('.0248')
    assert classify(1,1,1,fee,fee)=='unresolved'
    assert classify(16,1,1,Q(1,5),Q(1,5))=='safe'
    assert classify(0,1,1,1,1)=='invalid'
    print('500 positive scalings, 3500 product tests and cost identities passed.')

if __name__=='__main__':
    if sys.argv[1:]==['--test']:
        if not __debug__:raise SystemExit('Enable assertions.')
        test()
    elif len(sys.argv)==6:
        t,a,u,eta,sigma=map(Q,sys.argv[1:])
        out=classify(t,a,u,eta,sigma)
        print(out)
        if out=='invalid':
            raise SystemExit('T, lambda, reference speed and eta must be positive.')
        lo,hi=scaled(t,a,u)
        print(f'{lo} < critical common fee <= {hi}')
        print('The verdict refers to the specified model and input fees.')
    else:
        raise SystemExit(__doc__)

