"""Recheck the projection matrix and all time envelopes.

These tests use explicit lists of signed integer coefficients for each
homogeneous polynomial, independent of Lean's sign masks and the search.
"""
from fractions import Fraction as F
from math import isqrt
import re
from independent import data, U, J, P_COEFF, W_COEFF
from radial import ROOT, NODES, W, SHEETS, CUTOFF, LOSS, T, H, lin, times, conv, power

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")


def mul(*args):
    r = args[0]
    for a in args[1:]:
        r = conv(r,a)
    return r


def diff(a,b):
    return [x-y for x,y in zip(a,b,strict=True)]


def compare(a,b):
    assert all(x<=y for x,y in zip(a,b,strict=True))


def substitute(poly, x, y):
    """Sum poly[k] x^k y^(d-k), d one less than the list length."""
    v, u = [poly[-1]], [1]
    for k in reversed(poly[:-1]):
        u = conv(u,y)
        v = lin(conv(v,x), times(k,u))
    return v


def fee_and_fields(left,right):
    l,r = left[0],right[0]
    def weights(j):
        z = power(l,r,j)
        ref = power(1,1,j)
        x = diff(times(r**j,ref),z)
        y = diff(z,times(l**j,ref))
        return x,y,lin(x,y)
    x,y,sp = weights(3)
    a,b,sq = weights(4)
    n = power(l,r,4)
    u = power(T,T,4)
    p = substitute(P_COEFF,n,u)
    p2 = mul(p,p)
    p4 = mul(p2,power(T,T,52))
    w = times(10**10,substitute(W_COEFF,n,u))
    def curve(k):
        return lin(times(left[k],x),times(right[k],y))
    def ordinary(k):
        return lin(times(left[k],a),times(right[k],b))
    center = times(H,conv(sp,w))
    compare(conv(curve(1),p4),center)
    compare(center,conv(curve(2),p4))
    z = power(l,r,3)
    v = power(T,T,3)
    compare(mul(curve(3),p4,v),conv(center,z))
    compare(conv(center,z),mul(curve(4),p4,v))
    compare(mul(curve(5),p4,p2,p,sq),
            times(10**30,mul(w,ordinary(10),power(T,T,120),sp)))
    factor = times(10**10,mul(p,power(T,T,92),sq))
    for k,i in ((6,11),(8,12)):
        val = mul(w,ordinary(i),sp)
        compare(conv(curve(k),factor),val)
        compare(val,conv(curve(k+1),factor))
    for ordered_l,ordered_r,scaled_l,scaled_r in zip(
            left[-1],right[-1],left[-2],right[-2],strict=True):
        for k in range(4):
            val = mul(z,sp,lin(times(ordered_l[k],a),times(ordered_r[k],b)))
            ref = mul(v,sq,lin(times(scaled_l[k],x),times(scaled_r[k],y)))
            if k%2==0:
                compare(ref,val)
            else:
                compare(val,ref)


def adjoints(left, right):
    l,r = left[0]**4,right[0]**4
    b = 10**10
    def root(w):
        return isqrt(isqrt((T**4-w)*b**4//T**4))
    x,y = root(r),root(l)+1
    assert x<y and T**4*x**4 <= (T**4-r)*b**4
    assert T**4*y**4 >= (T**4-l)*b**4
    a = power(b,b,4)
    n = power(x,y,4)
    wl = diff(times(T**4,n),times(T**4-r,a))
    wr = diff(times(T**4-l,a),times(T**4,n))
    for d,(q,f,g) in enumerate(W["basis"],1):
        for i,c in enumerate((f,g)):
            k = 3 if i==0 else 0
            val = times((r-l)*H,conv(substitute(c,n,a),power(x,y,k)))
            u = times(q,power(b,b,4*(len(c)-2)+k))
            def line(j):
                return conv(u,lin(times(left[-1][d-1][j],wl),times(right[-1][d-1][j],wr)))
            compare(line(2*i),val)
            compare(val,line(2*i+1))


def matrix(code,sites):
    text = (ROOT / "Impact/Gap/WitnessData.lean").read_text()
    nodes = [data(x) for x in re.findall(r"^def n\d+ : Node := (.+)$", text, re.M)]
    entries = (ROOT / f"Impact/Sheets/C{code}/Factors.lean").read_text()
    rows = re.findall(r'^def u(\d+) : Entry := ⟨n(\d+),pt(\d+),(\d+),chunks% "([0-9,]+)",rowDigits% "([0-9,]+)"⟩$',entries,re.M)
    n = len(nodes)
    assert len(sites)==n==len(rows)==561
    mass = [e[7]+e[8] for e in nodes]
    tol = 10**19
    Q,FEE = 10**7,2529565
    mat = [[0]*n for _ in range(n)]
    balance = [0]*n
    factors = []
    peak = 0
    for i,(u,p,row) in enumerate(zip(nodes,sites,rows,strict=True)):
        a,b,c,diag,trans,vec = row
        assert int(a)==int(b)==int(c)==u[0]==i and u[2]==p[0]
        ds = list(map(int,vec.split(',')))
        assert len(ds)==n and sum(ds)<=2**71
        factors.append([x-3*10**18 for x in ds])
        balance[i] += FEE*(U*(u[6][0]-u[6][1]-p[10]*H)-int(diag)*(mass[i]+2))
        mat[i][i] = Q*(int(diag)-n*tol)
        codes = [int(t)+1 for t in trans.split(',')]
        assert len(codes)==max(i-1,1) and max(codes)<=2**32
        for j in range(i-1):
            edge = (u[10] >> (128*j)) % 2**128
            if not edge:
                continue
            z = codes[j]
            mat[i][j] = -edge*z
            # Use exact rationals for the two directed contributions.
            west = F(1845435*Q**3,z**3)
            east = F(95435*z**5,Q**5)
            a1 = 4375000*mass[j] - int(west*(mass[j]+2)) - 1
            a2 = 2625000*mass[i] - int(east*(mass[i]+2)) - 1
            balance[i] += edge*a1
            balance[j] += edge*a2
        for j in range(i+1):
            v = sites[j]
            mat[i][j] += Q*(p[11]*v[11]+p[12]*v[12])
            exact = sum(factors[i][k]*factors[j][k] for k in range(j+1))
            assert all(t==0 for t in factors[j][j+1:])
            peak = max(peak,abs(mat[i][j]-Q*exact))
    assert min(balance)>=0
    assert peak<=Q*tol
    print(code,"peak residual",F(peak,Q),"out of",tol,"minimum integer slack",min(balance),flush=True)


def cancellation():
    # Upper bound on pi via the Machin identity and alternating sums.
    def atan(k,d):
        return sum(F((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(d))
    beta = F(4442883,10**6)
    assert 2*(16*atan(5,17)-4*atan(239,8))**2 < beta**2
    assert beta < F(4443,1000)
    assert LOSS == F(31101,100)/CUTOFF and 70*beta < LOSS*CUTOFF
    assert F(1,40)-CUTOFF == F(1,6250)
    assert 1368 < F(35670000-2100625,100000000) / (CUTOFF-F(2459461718255046,10**17)) < 1369
    print("Normalization loss and rational margins passed.")


def main():
    assert len(W["basis"])==19
    for d,(q,f,g) in enumerate(W["basis"],1):
        assert q>0 and len(f)==len(g) and 2<=len(g)<=21
        assert sum(F(c,i+1) for i,c in enumerate(g))==0
        b = F(4,3)
        for i,c in enumerate(g):
            if i:
                b *= F(4*i,4*i+3)
            assert f[i]==c*b
    for code,fields in SHEETS.items():
        sites = fields["sites"]
        assert fields["basis"]==W["basis"]
        assert fields["cut"]==24840 and fields["denom"]==10**7
        (a,b),(c,d) = fields["matrix"]
        for row,orig in zip(sites,NODES,strict=True):
            assert row[0]==orig[0] and row[-1]==orig[-1] and row[-2]==orig[-2]
            assert 0<=row[1]<=row[2] and row[5]>=0 and row[10]>=0
            assert len(row[-1])==len(row[-2])==len(W["basis"])
            assert row[11]*10**6==orig[11]*a+orig[12]*b
            assert row[12]*10**6==orig[11]*c+orig[12]*d
        matrix(code,sites)
        for l,r in zip(sites,sites[1:]):
            try:
                fee_and_fields(l,r)
                if code=="0":
                    adjoints(l,r)
            except AssertionError:
                print("Check failed on", code,l[0],r[0])
                raise
        print("Sheet",code,"passed on 560 panels.",flush=True)
    cancellation()
    print("All time and matrix checks passed.")


if __name__=="__main__":
    main()
