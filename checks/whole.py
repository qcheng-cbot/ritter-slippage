"""Cross-check the whole-day estimates with Sturm chains over Q and
Cholesky tests of projected operators on independent irregular partitions.
No nonstandard Python dependencies. The latter checks are numerical only.
"""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")
getcontext().prec = 75

def strip(a):
    while a and not a[-1]:
        a.pop()
    return a

def remainder(a, b):
    a = a[:]
    while a and len(a) >= len(b):
        c = a[-1]/b[-1]
        for i in range(1, len(b)+1):
            a[-i] -= c*b[-i]
        strip(a)
    return a

def value(p,x):
    if x is None:  # sign at positive infinity
        return p[-1]
    a = F()
    for c in reversed(p):
        a = x*a + c
    return a

def positive(p, lo, hi):
    p = [F(c) for c in p]
    seq = [p, [i*c for i,c in enumerate(p)][1:]]
    while True:
        r = remainder(*seq[-2:])
        if not r:
            break
        seq.append([-x for x in r])

    def changes(x):
        vals = [value(a,x) for a in seq]
        sign = [y>0 for y in vals if y]
        return sum(a!=b for a,b in zip(sign, sign[1:]))
    assert value(p,lo)>0 and value(p,hi)>0
    assert changes(lo)==changes(hi)
    return len(seq)

def scalars():
    lengths = []
    lengths.append(positive([72,0,0,-1159,1440,0,0,1198,-2304,0,0,800], F(), None))
    a, b, c, d = map(F, ('1.05','6.35','6.5','.049'))
    z0 = F('1.57')
    floor = [F('.75'),0,b*d-1-a-b*b/(2*c),b,a-c/2]
    lengths.append(positive(floor, F(), z0))
    for r,m in [(F('.85'),F('.91')),(F('.75'),F('.84'))]:
        edge = [r+c*m*m/2,b*m,b*d-1-a-c*m,0,a]
        lengths.append(positive(edge, z0, None))
        assert z0*z0-z0*b/c>m and 2*z0>b/c
        for i in range(-1000,1001):
            z, q = F(abs(i),463), F(i,1000)*m
            vertex = z*z-b*z/c
            lhs = r+a*(z**4-z**2)-z**2+b*(d*z**2+z*q)+c*(q*q/2-z*z*q)
            assert lhs == value(floor,z)+r-F('.75')+c*(q-vertex)**2/2
            assert lhs > 0
    print('Sturm chain lengths',lengths,'with no roots in the specified intervals.')
    assert F('.817')**2 > F(2,3)
    assert F('.91')**2>F('.817') and F('.84')**2>F('.85')*F('.817')
    assert F('.75')*F('.817') < F('.613') < 2*F('.0245')**2*8**3
    # squared opposite speed ratio from a local tie, including the equality case
    for k in [F(4), F(4)+F(1,10**24), F(4)-F(1,10**24)]:
        u = 2*k/(1+k*k-4*k)
        assert (u<8) == (k*k>16)
        q2 = (2*F('.0245')*u)**2 * (1-k)**2*u/(1+k*k)
        if k<=4:
            assert q2>F('.613')
    print('4002 exact evaluations, both cutoff passes and the excluded equality case passed.')

def matrix(x):
    n=len(x)-1
    d=[b-a for a,b in zip(x,x[1:])]
    def w(y):
        return D(16)*y*y.sqrt()*y.sqrt().sqrt()/21 if y>0 else D()
    def entry(i,j):
        return (w(x[i+1]-x[j])-w(x[i]-x[j])
                -w(x[i+1]-x[j+1])+w(x[i]-x[j+1]))
    g=[[entry(i,j) if i>=j else D() for j in range(n)] for i in range(n)]
    # Both 2<y,Ky>-||PKy||^2 and 2<y,K*y>-||PK*y||^2.
    # P is the averaging projection on this irregular mesh.
    low=D(10)
    for A in (g,list(zip(*g))):
        L=[[D()]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1):
                a=A[i][j]+A[j][i]-sum(row[i]*row[j]/e for row,e in zip(A,d))
                a-=sum(L[i][k]*L[j][k] for k in range(j))
                if i==j:
                    assert a>0
                    low=min(low,a/g[i][i])
                    L[i][i]=a.sqrt()
                else:
                    L[i][j]=a/L[j][j]
    return low

def stress():
    rng=Random(750817)
    results=[]
    for n in [1,2,3,6,9,15,26,38]:
        for i in range(6):
            sizes=[rng.randrange(1,50000)**(i%3+1) for _ in range(n)]
            if i>=3:
                sizes[i%n]=1
            x=[D(sum(sizes[:i]))/sum(sizes) for i in range(n+1)]
            results.append(matrix(x))
    print(len(results)*2,'Cholesky tests passed. Smallest pivot relative to a diagonal',format(min(results),'.7g'))

if __name__=='__main__':
    scalars()
    stress()
    print('All whole-day checks passed.')

