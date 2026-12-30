"""Independent exact arithmetic for the two short certificates, using Python 3.10+."""
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions.")

# End of interval, buying fraction, buying root and selling root in hundredths.
cells = [
    (3,67,20,108), (5,58,16,95), (7,40,11,79), (8,0,0,62),
    (10,0,0,48), (15,0,0,38), (24,0,0,31), (63,0,0,27),
    (70,4,143,30), (79,9,146,31), (86,14,144,30), (91,19,137,28),
    (95,26,125,25), (97,36,114,21), (99,54,98,17), (100,100,79,0),
]


def check_table():
    t, X, Z = [Q(0)], [], []
    A = B = volume = Q(0)
    for row in cells:
        end,p,a,b = (Q(x,100) for x in row)
        assert t[-1] < end and 0 <= p <= 1 and min(a,b) >= 0
        h = end - t[-1]
        X.append(p*a**2-(1-p)*b**2)
        Z.append(p*a-(1-p)*b)
        volume += h * X[-1]
        A += h * (p*a**4+(1-p)*b**4)
        B += h * (p*a**2+(1-p)*b**2)
        t.append(end)
    assert t[-1] == 1 and volume == 0
    assert A == Q("0.209221484906") and B == Q("0.20912342")
    # Use jumps at knots, independently of the cell-pair sum in Lean.
    def jumps(v):
        return [a-b for a,b in zip(v+[0],[0]+v)]
    U,V = jumps(X),jumps(Z)
    lo = hi = Q(0)
    H = 10**24
    for i in range(len(t)):
        for j in range(i):
            n = Q(16*H,21)**4 * (t[i]-t[j])**7
            r = isqrt(isqrt(int(n)))
            assert r**4 <= n < (r+1)**4
            a,b = U[i]*V[j]*r, U[i]*V[j]*(r+1)
            lo += min(a,b)
            hi += max(a,b)
    lo,hi = lo/(H*(A+B)), hi/(H*(A+B))
    assert Q("0.024528378679") < lo <= hi < Q("0.024528378680")
    print("Net volume 0. Table score in (0.024528378679, 0.024528378680).")


# Polynomial lists in ascending order. All operations use exact coefficients.
def add(*xs):
    return [sum((p[i] for p in xs if i < len(p)),Q(0)) for i in range(max(map(len,xs)))]


def mul(*xs):
    a = [Q(1)]
    for p in xs:
        if not isinstance(p,list):
            p = [p]
        b = [Q(0)] * (len(a)+len(p)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(p):
                b[i+j] += u*v
        a = b
    return a


def compose(a,b):
    z = [Q(0)]
    for c in reversed(a):
        z = add(mul(z,b),[c])
    while len(z)>1 and z[-1]==0:
        z.pop()
    return z


def reflect(p):
    return compose(p,[1,-1])


def D(p):
    a = [Q(1)]
    for j in range(1,len(p)):
        a.append(a[-1]*Q(4*j,4*j-3))
    return [u*v for u,v in zip(p,a)]


def check_corners():
    # The two fourth-root approximations share double roots at 3/5 and 1.
    x = [0,1]
    x4 = [0,0,0,0,1]
    ll,ld = [975392,1836000],[33723,1610794,1166875]
    hh,hd = [453681,4832382,780625],[1189728,4876960]
    z = mul([-1,1],[-1,1],[-3,5],[-3,5])
    assert add(compose(ld,x4),mul(-1,compose(ll,x4),x,x,x)) == mul(
        z,[3747,19984,67446,75920,46675])
    assert add(compose(hh,x4),mul(-1,compose(hd,x4),x)) == mul(
        z,[50409,136656,202338,99920,31225])
    p = [1,Q(2,5),Q(29,5),-6]
    b = [Q(139,500),-Q(86,125),Q(118,125),-Q(21,50)]
    assert add(b,[-Q(57,500)]) == mul(Q(1,250),[1,-1],[41,-131,105])
    assert 131**2 < 4*41*105
    q = mul(p,p,b)
    f,g = D(p),reflect(D(reflect(q)))
    c = add(b,[Q(49,5000)])
    R = mul(3,Q(4443,50),p,p,Q(25,128),c,c)
    a = mul(2,p,b,f)
    lines = [(ll,ld),(hh,mul(x,hd))]
    count = 0
    for (u,v),(U,V) in product(lines,repeat=2):
        s = add(mul(a,u,reflect(V)),mul(g,v,reflect(U)),mul(-1,R,v,reflect(V)))
        n = len(s)-1
        assert n == 16
        for i in range(4):
            y = compose(s,[Q(i,4),Q(1,4)])
            # Power to Bernstein coefficients at fixed degree n.
            for k in range(n+1):
                z = sum(y[j]*Q(comb(k,j),comb(n,j)) for j in range(k+1))
                assert z > 0
                count += 1
    print("Both rational enclosures and",count,"strict Bernstein tests passed.")


if __name__ == "__main__":
    check_table()
    check_corners()

