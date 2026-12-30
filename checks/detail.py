"""Exact diagnostics for the bisection cost, signed moments and Haar responses."""
from fractions import Fraction as Q
from random import Random
from grid import a, d, lo, hi, lin, rho, w

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def credit(level, j):
    return sum(max(j-2**i, 0) for i in range(level))


def strip():
    assert lo(lin((1,d(1)), (1,d(-1)))) >= Q(1,50)
    assert hi(d(1)) < 0
    tests = 0
    for level in range(1,12):
        for j in range(-7, 2**level+1):
            assert credit(level,j) == max(0,j-1) + sum(credit(level-1,k)
                for k in [j//2,j-j//2])
            tests += 1
    print(tests,"cost identities for bisections including odd lags passed.")
    tests = 0
    for u in list(range(1,25))+[31,32,33,126,127,128,129,255,257,512,1024]:
        for m in range(1,u+1, max(1,u//11)):
            q = lin(*((j-m,d(j)) for j in range(m+1,u+1)))
            r = lin((1,a(m)),(-1-(u-m),a(u)),(u-m,a(u+1)))
            assert q == r
            tests += 1
        C = lin(*((credit(u.bit_length(),j),d(j)) for j in range(2,u+1)))
        assert hi(C) <= 7
    print(tests,"positive-part sums and 35 intervals for the total credit passed.")
    for i in range(1,28):
        u = 2**i
        assert a(u) == lin((Q(1,2),rho(w(u//2))))
        assert hi(lin((1+u,a(u)),(-u,a(u+1)))) <= 2*Q(6,7)**(i-1)
    print("27 terminal weights passed.")


def oriented(rng):
    checked=0
    for n in [1,2,3,4,7,8,15,18,32,35,64]:
        for _ in range(12):
            x,z = [{i:rng.randint(-1200,1200) for i in range(n)} for _ in range(2)]
            R = lambda j: sum(x.get(i+j,0)*z[i] for i in range(n))
            H = lambda j: R(j)-R(-j)
            S = lambda j: R(j)+R(-j)-2*R(0)
            nmax = 2**(n-1).bit_length()
            q = lin(*((2*R(j),d(j)) for j in range(-1,nmax+1)))
            t = lin((S(1),d(1)), (S(1),d(-1)),
                    (-(1+nmax)*H(1)-2*R(0),a(nmax)),
                    (nmax*H(1)+2*R(0),a(nmax+1)),
                    *((S(j)+H(j)-j*H(1),d(j)) for j in range(2,nmax+1)))
            assert q == t
            for j in range(n+3):
                k=rng.randrange(n+4)
                val=0
                for i in range(-j-k,n+1):
                    u,v,r=i,i+j,i+j+k
                    val+=(x.get(u,0)-x.get(v,0))*(z.get(r,0)-z.get(v,0))
                    val-=(z.get(u,0)-z.get(v,0))*(x.get(r,0)-x.get(v,0))
                assert val == H(j)+H(k)-H(j+k)
                checked+=1
    print("132 symbolic decompositions and",checked,"oriented triangle sums passed.")


def haar(rng):
    # Formal F values. A second calculation with the reflected order tests
    # terminal signs at the same knots. All coefficients are rational.
    def F(t):
        return {t:Q(1)} if t>0 else {}
    def pulse(a,b,t,direction):
        if direction==1:
            return lin((1,F(t-a)),(-1,F(t-b)))
        return lin((1,F(b-t)),(-1,F(a-t)))
    count=0
    for n in [1,2,3,5,8,9,14,33,65]:
        for _ in range(4):
            c=[Q(rng.randint(-100,100),rng.randint(1,101)) for i in range(2*n)]
            for sign in [1,-1]:
                for t in [0,2*n,-3,2*n+2,n,Q(1,3),Q(2*n*5-1,5)]:
                    def p(a,b): return pulse(a,b,t,sign)
                    top = lin(*((v,p(i,i+1)) for i,v in enumerate(c)))
                    low = lin(*(((c[i]+c[i+1])/2,p(i,i+2)) for i in range(0,2*n,2)))
                    diff=lin(*(((c[i]-c[i+1])/2,lin((1,p(i,i+1)),(-1,p(i+1,i+2))))
                                  for i in range(0,2*n,2)))
                    assert lin((1,top),(-1,low)) == diff
                    count+=1
    print(count,"symbolic comparisons of the Haar expansion passed.")


def constants():
    assert 2*Q(25,64)+Q(10**18,5200*10**15)*Q(25,64) <= 1
    assert Q(6,7)**4 >= Q(1,2)
    assert Q(9,8)*Q(6,7) <= Q(99,100)**3
    assert Q(4*10**12,1)/(1-Q(99,100)) == 4*10**14
    for k in range(256):
        assert 2*10**23 * Q(6,7)**(k+1)*2*10**10*(9+k) <= (10**12*Q(99,100)**k)**3
        assert (16**k)**7 == (128**k)**4
        assert Q(5*10**33,128**k)+Q(2,6*128**k) <= Q(5*10**33+1,128**k)
    print("256 dyadic charges and series errors passed.")


if __name__ == "__main__":
    strip()
    rng=Random(117219)
    oriented(rng)
    haar(rng)
    constants()

