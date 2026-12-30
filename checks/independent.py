"""Independent audit of both integer certificates.

Reads Lean literals directly. No calls to the search or witness generators.
Uses a jump identity and binary search for the lower bound, homogeneous
Bernstein coefficients on each closed band for the upper bound.
Run with Python 3.10 or newer, without -O.
"""
from ast import literal_eval
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import zip_longest
from math import comb, lcm
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable Python assertions for this audit.")

ROOT = Path(__file__).resolve().parent.parent
LO = F(24594412, 10**9)
HI = F(2484,100000)


def data(s):
    return literal_eval(s.replace("⟨", "(").replace("⟩", ")"))


def decimal(x, places=22):
    with localcontext() as c:
        c.prec = places
        return str(Decimal(x.numerator) / Decimal(x.denominator))


def lower():
    text = (ROOT / "Impact/Witness.lean").read_text()
    T, R, M, _ = map(int, re.search(r"def sc : Scale := ⟨([0-9,]+)by", text)[1].strip(",").split(","))
    cells = [v for line in re.findall(r"def rates\d+ : List Rate := (\[.*?\])", text, re.S)
             for v in data(line)]
    x, z, times = [0], [0], [0]
    cost, volume, net = 0, 0, 0
    for i, (l, r, m, a, b, _, _) in enumerate(cells):
        assert l == times[-1] < r <= T and 0 <= m <= M and min(a, b) >= 0
        times.append(r)
        x.append(m*a*a - (M-m)*b*b)
        z.append(m*a - (M-m)*b)
        net += (r-l)*x[-1]
        volume += (r-l)*(m*a*a + (M-m)*b*b)
        cost += (r-l)*(m*a**4 + (M-m)*b**4)
    x.append(0)
    z.append(0)
    assert net == 0 and times[-1] == T and cost > 0 and volume > 0
    A, B = F(cost, T*M*R**4), F(volume, T*M*R**2)
    # -J = sum of products of jumps times the second primitive of G.
    H = 10**29
    lo, hi = 0, 0
    for i in range(len(times)):
        for j in range(i):
            product = (x[i+1]-x[i])*(z[j+1]-z[j])
            if not product:
                continue
            a, b = 0, H
            target = (times[i]-times[j])**7*(16*H)**4 // (T**7 * 21**4)
            while b-a > 1:
                m = (a+b)//2
                if m**4 <= target:
                    a = m
                else:
                    b = m
            assert a**4 <= target < b**4
            lo += min(product*a, product*b)
            hi += max(product*a, product*b)
    jlo, jhi = (F(v, H*M*M*R**3) for v in (lo, hi))
    assert A+B >= F(2, 5)
    assert jlo > F(2459441216, 10**11)*(A+B) > LO*(A+B) > 0
    assert jhi < F(24594413,10**9)*(A+B)
    print(f"Lower witness, {len(cells)} cells. Net volume = {net}.")
    print(f"A = {decimal(A)}    B = {decimal(B)}")
    print(f"-J/(A+B) near {decimal(jlo/(A+B))}, enclosure width < 10^-23")
    assert (jhi-jlo)/(A+B) < F(1,10**23)
    # A separate small example uses a different, hand-sized certificate.
    assert F(16,21)**4*F(3,4)**7 < F("0.46053")**4
    assert F(16,21)**4*F(1,4)**7 < F("0.067344")**4
    assert F(1,20) - F(3,40*168) - F(13,160)*F("0.46053") - F(63,800)*F("0.067344") > F("0.02192")*F(3191,10240)


T, U, J, Y = 10**7, 10**20, 10**24, 10**48
S = T**4
K = 0
DEGREE = 76


def plus(*arrays):
    return [sum(xs) for xs in zip_longest(*arrays, fillvalue=0)]


def times(n, a):
    return [n*v for v in a]


def product(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def reverse(p):
    v = [p[-1]]
    for c in p[-2::-1]:
        v = plus([c], product([1, -1], v))
    return v


def abel(p):
    # a_k = 4^k k! / product(4j-3, 1 <= j <= k).
    out = []
    for k, c in enumerate(p):
        v = c
        for j in range(1, k+1):
            v *= F(4*j, 4*j-3)
        out.append(v)
    return out


def ordinary(name,degree):
    text = (ROOT / 'Impact/Gap/Weight.lean').read_text()
    row = re.search(r"^def "+name+r" \(t : ℝ\) : ℝ := (.+)$",text,re.M)[1]
    terms = re.findall(r'\((-?\d+(?:/\d+)?)\)\*t\^(\d+)',row)
    assert [int(n) for _,n in terms] == list(range(degree+1))
    values = [F(v)*10**10 for v,_ in terms]
    assert all(v.denominator == 1 for v in values)
    return [int(v) for v in values]


P_COEFF = ordinary("baseline",10)
W_COEFF = ordinary("weightPoly",33)


def controls(poly):
    n = len(poly)-1
    return [sum(F(poly[j]*comb(k,j),comb(n,j)) for j in range(k+1)) for k in range(n+1)]


def pos(poly,depth=0):
    c = controls(poly)
    def split(c,h):
        if min(c)>0:
            return
        assert h < 20
        lo = [c[0]]
        hi = [c[-1]]
        while len(c)>1:
            c = [(x+y)/2 for x,y in zip(c,c[1:])]
            lo.append(c[0])
            hi.append(c[-1])
        split(lo,h+1)
        split(hi[::-1],h+1)
    split(c,depth)


def basis():
    pos(P_COEFF)
    pos(W_COEFF)
    p = [F(k,10**10) for k in P_COEFF]
    weight = [F(k,10**10) for k in W_COEFF]
    p3 = product(product(p,p),p)
    q = product(weight,p3)
    price = product(p,product(weight,weight))
    bag = [weight,price,times(F(175,4),product(abel(p3),weight)),
           times(F(105,4),reverse(abel(reverse(q))))]
    den = lcm(*(v.denominator for a in bag for v in a))
    return q, den, [[int(v*den) for v in a] for a in bag]


def moment(q, z, k):
    # Substitute t = s^4 before evaluating the two elementary primitives.
    a = F(z,T)
    return sum(F(4,4*(i+k)+1)*c*a**(4*(i+k)+1) for i,c in enumerate(q))


def geometry(nodes, q):
    for i, n in enumerate(nodes):
        number, l, z, r, gain, y, _, left, right, *_ = n
        assert number == i and 0 <= l <= z <= r <= T and y <= z**4
        if i == 0:
            assert l == z == 0
        else:
            previous = nodes[i-1]
            assert previous[2] == l < z == previous[3]
            assert gain*y <= gain*l**4 + (z**4-l**4)*previous[4]
        if i == len(nodes)-1:
            assert z == r == T
        for low, high, arm, up in [(l,z,left,True), (z,r,right,False)]:
            if low == high:
                assert arm == 0
                continue
            m0, m1 = [moment(q,high,k) - moment(q,low,k) for k in (0,1)]
            area = (S*m1-low**4*m0)/(high**4-low**4)
            if not up:
                area = m0-area
            assert arm <= U*area < arm+1


def matrix(nodes):
    n, tol = len(nodes), 10**19
    C = [[((u[10] >> (128*j)) % (2**128) if i>=j+2 else 0)
          for j in range(n)] for i,u in enumerate(nodes)]
    L = [[x-10**18 for x in v[12]] for v in nodes]
    low = [u[7]+u[8] for u in nodes]
    worst = 0
    for i,u in enumerate(nodes):
        assert len(u[12]) == n and sum(u[12]) == u[13]
        off = 0
        for j,v in enumerate(nodes):
            w = C[i][j]+C[j][i]
            off += w*low[j]
            rhs = sum(x*y for x,y in zip(L[i],L[j]))
            error = abs(K-w+(u[9]-n*tol if i==j else 0)-rhs)
            worst = max(error,worst)
        assert u[9] >= 0
        assert u[9]*(low[i]+2) + F(36,1000)*K*(sum(low)+2*n) <= U*(u[6][0]-u[6][1])+off
    assert worst <= tol
    total = 0
    for i in range(n-1):
        for j in range(i):
            r = (nodes[i][11] >> (32*j)) % 2**32
            assert r > 0
            for k in (i,i+1):
                for l in (j,j+1):
                    z, a, y = nodes[k][2], nodes[l][4], nodes[l][5]
                    cap = 7588695*z**3*a*S*(11*r**4 - 7*(z**4-y))
                    assert (C[k][l]==0 and a==0) or (1600000*C[k][l]*r**11 < cap)
                    total += 1
    print(f"Upper witness, {n} knots and {total} tangent tests.")
    print(f"Maximum absolute Gram residual = {worst}, allowance = {tol}.")


def hom(a, l, r):
    # Substitute t = (l+r*y)/(S*(1+y)). Keep S^76*(1+y)^76 implicit.
    v = [a[-1]]
    step = 1
    for k in range(1, len(a)):
        v = product([l,r],v)
        step *= S
        c = step*a[-1-k]
        v = [x + c*comb(k,i) for i,x in enumerate(v)]
    j = DEGREE-len(a)+1
    return product(v, [comb(j,i)*S**j for i in range(j+1)])


def positive(coeffs, label):
    # All coefficients nonnegative implies validity up to both endpoints.
    if min(coeffs) < 0:
        raise ArithmeticError(f"Negative homogeneous coefficient at {label}")


def bands(nodes, panels, den, polys):
    total = 0
    ones = [comb(DEGREE,k) * den * S**DEGREE for k in range(DEGREE+1)]
    for i, row in enumerate(panels):
        if i == len(nodes)-1:
            assert not row
            break
        l, r = nodes[i][2]**4,nodes[i+1][2]**4
        width = r-l
        last = l
        for a,b,z0,z1,v0,v1 in row:
            assert a == last < b <= r
            last = b
            total += 1
            for line,x,y in [(z0,a,b),(v0,S-b,S-a)]:
                assert min(line) >= 0
                assert all((line[0]+line[1]*t)**4*S**3 <= Y**4*t**3 for t in (x,y))
            for c,d in (z1,v1):
                assert d > 0 and 256*c*(S*d)**3 >= 27*Y**4
            P,Q,Fp,G = [hom(v,a,b) for v in polys]
            def ramp(fn):
                return [(r-x)*fn(nodes[i])+(x-l)*fn(nodes[i+1]) for x in (a,b)]
            A = ramp(lambda n:n[4])
            H = ramp(lambda n:n[6][0]-n[6][1])
            def z(line):
                return [line[0]+line[1]*x for x in (a,b)]
            def v(line):
                return [line[0]+line[1]*(S-x) for x in (a,b)]
            foot = plus(times(J*width,product(z(z0),ones)),times(-Y,product(A,P)))
            positive(foot,(i,a,"support"))
            top = plus(times(J*width*Y,product([1,1],Fp)),times(-Y,product(H,P)))
            for zline in (z0,z1):
                u = z(zline)
                signed = top
                addend = times(J*Y*width,product([1,1],product(u,G)))
                for vline in (v0,v1):
                    positive(plus(product(v(vline),signed),addend),(i,a,"potential"))
        assert last == r
    assert total == 1946
    print(f"Homogeneous polynomial tests = {total*5} on {total} closed bands.")


def upper():
    files = sorted((ROOT / "Impact/Gap").glob("Witness*.lean"), key=lambda p: (len(p.name), p.name))
    assert len(files) == 21
    text = "\n".join(f.read_text() for f in files)
    nodes = [data(x) for x in re.findall(r"^def n\d+ : Node := (.+)$",text,re.M)]
    panels = [data(x) for x in re.findall(r"def panels\d+ : List Band := (\[.*?\])",text,re.S)]
    assert len(nodes)==len(panels)==561
    q, den, polys = basis()
    geometry(nodes, q)
    matrix(nodes)
    bands(nodes,panels,den,polys)
    assert 0 < LO < HI < F(3,100)
    print("All independent integer and rational checks passed.")


if __name__ == "__main__":
    lower()
    upper()
