"""Integer arithmetic for the centered upper-bound certificate."""
from fractions import Fraction as F
from itertools import zip_longest
from math import comb, isqrt, lcm
from pathlib import Path

T = 10**7
S = T**4
Y = 10**48
J = 10**24
K = J * 0
SIGMA = 0
d = F(2529565,100000)
eps = F(36,1000)

def z(a): return (max(a,0),max(0,-a))
def add(p,q):return [a+b for a,b in zip_longest(p,q,fillvalue=0)]
def scale(c,p):return [c*b for b in p]
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):r[i+j]+=x*y
    return r
def flip(p):
    return [(-1)**i*sum(comb(j,i)*p[j] for j in range(i,len(p))) for i in range(len(p))]
def frac(p):
    c=F(1);r=[]
    for i,x in enumerate(p):
        if i:c*=F(4*i,4*i-3)
        r.append(c*x)
    return r
def to_int(q):
    assert int(q)==q
    return int(q)
def power(poly,k):
    v=[1]
    for _ in range(k):v=mul(v,poly)
    return v
M = S//2
U = 10**20
UNIT=10**10
baseCoeffs=[8104703830, 2652879615, -1609691665, -814186429, 65371058, -392522534, 36739579, -84263767, -125803701, 38790980, -48099175]
auxCoeffs=[17517570662, 6675046407, -8153273315, -1980471335, -2038966156, -2839342148, 152967390, -1411932220, -1471952565, -75595679, -1318715112, -327105229, -309986898, -777186927, -307940463, -254796130, -455759989, -98485902, -354447519, -198457483, -57121076, -209251069, -87499717, -80674575, -121787710, -4406429, -69647972, -64218432, 13619076, -36983393, -27648162, 9354523, -13284134, -5876274]
def mono(co):
    polys=[[1],[-1,2]]
    for i in range(2,len(co)):
        polys.append(add(mul([-2,4],polys[-1]),scale(-1,polys[-2])))
    terms=[0]
    for a,b in zip(co,polys):terms=add(terms,scale(a,b))
    return scale(F(1,UNIT),terms)
def bernform(v):
    d=len(v)-1
    return [to_int(UNIT*sum(c*comb(d-j,i-j) for j,c in enumerate(v[:i+1]))) for i in range(d+1)]
p=mono(baseCoeffs)
bent=mono(auxCoeffs)
p3=power(p,3)
q=mul(p3,bent)
price=mul(p,power(bent,2))
f=frac(p3);g=flip(frac(flip(q)))
def shift(a):
    return [sum(comb(j,i)*a[j]*F(1,2**(j-i)) for j in range(i,len(a))) for i in range(len(a))]
group=list(map(shift,[bent,price,scale(F(175,4),mul(f,bent)),scale(F(105,4),g)]))
D=lcm(*(u.denominator for w in group for u in w))*S**max(len(v)-1 for v in group)
P,Q,FP,G=[[to_int(D*u/S**i) for i,u in enumerate(w)] for w in group]
Am=[u*F(4,4*i+1) for i,u in enumerate(q)]
Bm=[u*F(4,4*i+5) for i,u in enumerate(q)]
Den=lcm(*(x.denominator for x in Am+Bm))*T**(4*len(q)+1)
AmI=[to_int(Den*x/T**(4*i+1)) for i,x in enumerate(Am)]
BmI=[to_int(Den*x/T**(4*i+5)) for i,x in enumerate(Bm)]
def mass(t):return sum(a*t**(4*i+1) for i,a in enumerate(AmI))
def mass1(t):return sum(a*t**(4*i+5) for i,a in enumerate(BmI))
def lower(l,r,p):
    if r<=M:l,r,p=M-r,M-l,[a*(-1)**k for k,a in enumerate(p)]
    else:
        assert l>=M
        l,r=l-M,r-M
    a=b=c=d=e=f=0
    for v in reversed(p):
        a,b,c,d,e,f=v+l*a, a+l*b, b+l*c, c+l*d, d+l*e, e+min(l*f,r*f)
    for x in (e,d,c,b,a):f=x+min(0,(r-l)*f)
    return f
def rad(u,v=1):
    a=isqrt(isqrt(u//v))
    assert v*a**4<=u<v*(a+1)**4
    return a
def lines(l,r):
    y0=rad(Y**4*l**3,S**3);y1=rad(Y**4*r**3,S**3)
    b=(y1-y0)//(r-l);a=y0-b*l
    assert a>=0 and b>=0 and a+b*r<=y1
    k=rad(2*(3*Y)**4,(4*S)**4*(l+r)//S)
    j=-((-27*Y**4)//(256*S**3*k**3))
    assert k>0 and 256*j*(k*S)**3>=27*Y**4
    return (a,b),(j,k)
def rise(q):a,b=q;return [a+b*M,b]
def fall(q):a,b=q;return [a+b*M,-b]
def band(l,r,h,a,w):
    zl,zu=lines(l,r); vl,vu=lines(S-r,S-l)
    foot=add(scale(J*D*w,rise(zl)),scale(-Y,mul(a,P)))
    if lower(l,r,foot)<0:return None
    term=add(scale(J*Y*w,FP),scale(-Y,mul(h,P)))
    for y in (rise(zl),rise(zu)):
        left=add(term,scale(-SIGMA*J*w,mul(y,Q)))
        right=scale(J*Y*w,mul(y,G))
        for v in (fall(vl),fall(vu)):
            if lower(l,r,add(mul(v,left),right))<0:return None
    return (l,r,zl,zu,vl,vu)
def split(l,r,h,a,w,depth=0):
    if l<M<r:s=M
    else:
        v=band(l,r,h,a,w)
        if v is not None:return [v]
        if depth>34:raise ValueError((l,r,h,a,depth))
        s=(l+r)//2
    return split(l,s,h,a,w,depth+1)+split(s,r,h,a,w,depth+1)
def triangle(l,z,r):
    L=0 if z==l else (S*(mass1(z)-mass1(l))-l**4*(mass(z)-mass(l)))*U//(Den*(z**4-l**4))
    R=0 if z==r else (r**4*(mass(r)-mass(z))-S*(mass1(r)-mass1(z)))*U//(Den*(r**4-z**4))
    assert L>=0 and R>=0 and L+R>0
    return L,R
def load(seed):
    x=[];h=[];a=[]
    for line in Path(seed).read_text().strip().splitlines():
        z,b,c=map(int,line.split())
        x.append(z);h.append(b*(J//10**10));a.append(c*(J//10**12))
    assert x[0]==0 and x[-1]==T
    nodes=[];bands=[]
    for i,z in enumerate(x):
        j=max(0,i-1);k=min(i+1,len(x)-1)
        l,r=x[j],x[k];L,R=triangle(l,z,r)
        down=min(z**4,l**4+(z**4-l**4)*a[j]//a[i]) if a[i] else 0
        nodes.append((l,z,r,h[i],a[i],down,L,R))
        def line(v):return [(r**4-M)*v[i]+(M-z**4)*v[k],v[k]-v[i]]
        bands.append(split(z**4,r**4,line(h),line(a),r**4-z**4) if i!=k else [])
    return nodes,bands

def matrix(nodes):
    n=len(nodes)
    C=[[None if i>j+1 and j else 0 for j in range(n)] for i in range(n)]
    roots=[[0]*n for i in range(n)]
    for i in range(n-1):
        for j in range(i):
            hi=nodes[i+1][1]**4-nodes[j][5];lo=nodes[i][1]**4-nodes[j+1][5]
            mid=(hi+lo)//2
            spread=(hi-lo)//2
            r=rad(max(mid+spread*spread//max(mid,spread),hi*78//100))+1
            roots[i][j]=r
            for k in [i,i+1]:
                t=nodes[k][1]
                for h in [j,j+1]:
                    a,w=nodes[h][4:6]
                    num=7588695*a*t**3*S*(11*r**4+7*w-7*t**4)
                    den=1600000*r**11
                    assert num>=0
                    c=max(0,(num-1)//den)
                    C[k][h]=c if C[k][h] is None else min(c,C[k][h])
    E=[[C[i][j]+C[j][i] for j in range(n)] for i in range(n)]
    R=[u[6]+u[7] for u in nodes]
    Z=[]
    for i,(_,_,_,h,_,_,_,_) in enumerate(nodes):
        v=(U*h+sum(b*w for b,w in zip(E[i],R))-K*eps*sum(z+2 for z in R))//(R[i]+2)
        assert v>=0
        Z.append(v)
    A=[[K-E[i][j]+(Z[i] if i==j else 0) for j in range(n)] for i in range(n)]
    return C,E,Z,A,roots
