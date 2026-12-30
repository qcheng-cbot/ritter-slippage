"""Independent polynomial audit of the disk and tail constraints.

The inputs are signed integers. We use lists of actual coefficients, with
ordinary convolution and the expanded discriminant of a depressed quartic.
There is no packed arithmetic here. Run this together with regenerate.py.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions.")

ROOT = Path(__file__).resolve().parent.parent
SHEETS = {c:json.loads((ROOT / ("scripts/sheet"+c)).read_text()) for c in "0abcdefhijklmno"}
W = SHEETS["0"]
TILES = json.loads((ROOT / "scripts/rays").read_text())
U, H, T, S = 10**9, 10**12, 10**7, 400000
CUTOFF = F(2484,100000)
LOSS = 70*F(4443,1000)/CUTOFF
NODES = W["sites"]
counts = Counter()


def conv(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    result[i+j] += x*y
    return result


def times(n, v):
    return [n*k for k in v]


def lin(*terms):
    return [sum(row) for row in zip(*terms, strict=True)]


def power(a, b, n):
    return [comb(n,i)*a**(n-i)*b**i for i in range(n+1)]


@lru_cache(None)
def shapes(l, h):
    a, b = l
    c, d = h
    assert 0 <= a*d < b*c
    f = lambda i: power(a,c,i)
    g = lambda i: power(b,d,i)
    return (g(4), conv(f(3),g(1)), g(5), f(5), g(8),
            conv(f(3),g(5)), conv(f(4),g(4)), conv(f(5),g(3)), f(8), g(2))


def branch(values, left, right):
    D, a, a3, b, b5, c, c3, c4, c5, c8 = values
    v, w, q, r, i, j, k, o, l, m = shapes(left,right)
    C = [c*t + c3*u + c4*x + c5*z + c8*y for t,u,x,z,y in zip(i,j,k,o,l)]
    if min(C) < 0:
        return False
    A = [a*t+a3*u for t,u in zip(v,w)]
    B = [b*t+b5*u for t,u in zip(q,r)]
    aa = None
    h = min(A) >= 0
    g = min(B) >= 0
    if D == 0:
        counts["zero leading term"] += 1
        return g and h
    if not h:
        aa = conv(A,A)
        h = all(t <= 4*D*u for t,u in zip(aa,C))
    if g and h:
        counts["A or F, B"] += 1
        return True
    if not g and not h:
        return False
    if aa is None:
        aa = conv(A,A)
    bb = conv(conv(B,B),m)
    q = lin(times(27*D,bb),times(2,conv(A,lin(aa,times(-36*D,C)))))
    if h and max(q) <= 0:
        counts["A or F, Q"] += 1
        return True
    if not h and min(q) < 0:
        return False
    # The quartic discriminant divided by D, in homogeneous coordinates.
    # Use 16 C (4DC-A^2)^2 + [4 A (36 DC-A^2) - 27 D B^2] B^2.
    f = lin(times(4*D,C), times(-1,aa))
    z = lin(times(4,conv(A,lin(times(36*D,C),times(-1,aa)))),times(-27*D,bb))
    delta = lin(times(16,conv(C,conv(f,f))),conv(z,bb))
    assert len(delta) == 25
    counts["positive discriminant" if h else "negative discriminant"] += 1
    return min(delta) >= 0 if h else max(delta) <= 0


def radial(values, hint, start=(0,1), stop=(1,0)):
    assert values[0] >= 0 and 0 <= hint < 1 << (32*64)
    previous = start
    while True:
        current = (hint % 65536, (hint >> 16) % 65536) if hint else stop
        assert branch(values,previous,current), (values, previous, current)
        if not hint:
            break
        previous = current
        hint >>= 32


def rails(q, row):
    # Lower endpoint multiplied by a signed coefficient.
    return min(q*row[0], q*row[1])


def polynomial(site,a,b,l,r,vec,L,shift,K,cash,i,j):
    z, lo, hi, wl, wh, level, al, ah, bl, bh, _, _, _, bounds, _ = site
    f = sum(rails(-j*n,y[:2]) for n,y in zip(vec,bounds))
    g = sum(rails(i*n,y[2:]) for n,y in zip(vec,bounds))
    h = rails(-i*a,(al,ah))+rails(-i*b,(bl,bh))
    unit = F(z,T)**3
    main = U*K
    return [main*unit//1, (main+j*L)*unit//1, i*j*main*unit//1,
            f//H, LOSS*U*rails(-i*j,(wl,wh))//H, cash, CUTOFF*g//H,
            (l+r)*U*h//(S*H), rails(i*shift,(lo,hi))//H, U*level//H]


def money(a,b,line):
    l,r,vec,L,mu,K,prices = line
    assert len(prices) == len(NODES) and len(vec) == len(W["basis"])
    assert K >= 1
    for site, payment in zip(NODES, prices):
        assert len(site[-2]) == len(vec)
        cash, *hints = payment
        assert cash >= 0 and len(hints) == 4
        for (i,j),hint in zip(product([1,-1],repeat=2),hints):
            radial(polynomial(site,a,b,l,r,vec,L,mu,K,cash,i,j),hint)


def budget(pay):
    # Integrate exactly in x=t^(1/4), checking the rounded-up integer
    # charge against the primitive of 4*(A+B*x^3) on each panel.
    assert len(pay) == len(NODES)
    z = [node[0] for node in NODES]
    total = 0
    for (x,*_),(y,*_),l,r in zip(pay,pay[1:],z,z[1:]):
        assert min(x,y)>=0
        a = F(l,T)
        b = F(r,T)
        slope = F(y-x)/(b**3-a**3)
        integral = (x-a**3*slope)*4*(b-a)+slope*(b**4-a**4)
        total += (integral*H*T)//1+1
    return F(total,H*T*U)


def guard():
    assert len(NODES) == len(W["guards"]) and W["mult"] >= 1
    for site,(g,up,dn,large,ll,lr,rl,rr) in zip(NODES,W["guards"]):
        assert min(g,large)>0
        for j,full,low,high in ((1,up,ll,lr),(-1,dn,rl,rr)):
            v = polynomial(site,0,0,0,0,[],0,0,W["mult"],0,1,j)
            assert v == polynomial(site,0,0,0,0,[],0,0,W["mult"],0,-1,-j)
            radial(v[:-1]+[v[-1]-g],full)
            v[-1] -= large
            radial(v,low,stop=(1,2))
            radial(v,high,start=(5,1))


def outer(a,b,c,mu,pay):
    for site,margin,row in zip(NODES,W["guards"],pay,strict=True):
        g,G = margin[0],margin[3]
        cash,*hints = row
        assert len(hints)==6
        for i,(small,big,allx) in ((1,hints[:3]),(-1,hints[3:])):
            v = polynomial(site,a,b,1,1,[],0,mu,0,cash,i,1)
            v[:5] = [0]*5
            assert v[6]==0
            v[-1] = g
            radial(v,small,stop=(1,10))
            radial(v,big,start=(5,8))
            v[-1] = G
            radial(v,allx)
    return budget(pay)/F(c,S**2)


def rectangles(node,l,r,b,t,used):
    if not node:
        assert max(abs(l),abs(r),abs(b),abs(t))<=2400
        return 1
    if len(node)==2:
        j,sg=node
        assert 0<=j<len(TILES["rays"]) and sg in (0,1)
        code,((x,y,c),_)=TILES["rays"][j]
        if sg:
            x,y=-x,-y
        R2=x*x+y*y-c
        # An independent check by the distance to the farthest corner.
        (a,g),(h,k)=SHEETS[code]["matrix"]
        assert max((a*u+g*v-x*10**6)**2+(h*u+k*v-y*10**6)**2
                   for u,v in product([l,r],[b,t]))<=R2*10**12
        used.add(j)
        return 1
    kind,h,left,right=node
    if kind=="x":
        assert l<h<r
        return rectangles(left,l,h,b,t,used)+rectangles(right,h,r,b,t,used)
    assert kind=="y" and b<h<t
    return rectangles(left,l,r,b,h,used)+rectangles(right,l,r,h,t,used)


def main():
    global NODES
    assert NODES[0][0] == 0 and NODES[-1][0] == T
    assert all(x[0]<y[0] for x,y in zip(NODES,NODES[1:]))
    guard()
    guardcount = sum(counts.values())
    print("Guard charts",guardcount,flush=True)
    assert len(W["angles"]) == len(W["tails"]) == 8
    ratios = []
    for cfg,(shift,pay) in zip(W["angles"],W["tails"],strict=True):
        ratios.append(outer(*cfg[:3],shift,pay))
    assert max(ratios)<1
    print("Tail charts",sum(counts.values())-guardcount,
          "maximum budget fraction",max(ratios),flush=True)
    before = sum(counts.values())
    vertex = (10**6,0)
    limit,spent = F(0),0
    for cfg in W["angles"]:
        a,b,c,x,y,u,v = cfg
        assert (x,y) == vertex and x*v > y*u and min(y,v)>=0 and c>0
        for (f,g),(h,k) in product([vertex,(u,v)],repeat=2):
            assert (a*f+b*g)*(a*h+b*k) >= c*(f*h+g*k)
        vertex = u,v
        assert 72000000<=c<=101000000
    assert vertex == (-10**6,0)
    used = set()
    radius = 101000000000
    assert 2*2400**2 == 72000000*F(2,5)**2 == 11520000 and radius**2>=101000000*10**14
    number = rectangles(TILES["tree"],-radius,radius,0,radius,used)
    assert number==3097 and used==set(range(133))
    print("All",number,"rectangles verified by exact squared distances.",flush=True)
    for code,((a,b,c),pieces) in TILES["rays"]:
        NODES = SHEETS[code]["sites"]
        assert 0<c<a*a+b*b
        [line]=pieces
        assert line[:2]==[1,1]
        fraction=budget(line[-1])/F(c,S**2)
        assert 0<=fraction<=1
        limit=max(limit,fraction)
        money(a,b,line)
        spent+=1
        if not spent%10:
            print("Verified",spent,"disk budgets and all their charts.",flush=True)
    assert spent==133
    print("Largest fraction of disk budget spent",limit)
    print(spent*4*len(NODES),"families and",sum(counts.values())-before,"disk charts.")
    print("All charts",sum(counts.values()),dict(counts))
    print("All exact radial checks passed.")


if __name__=="__main__":
    main()

