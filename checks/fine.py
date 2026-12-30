"""Reconstruct the 1,024-cell schedule and enclose its score by summing jumps.

Use the Lean rate literals. No packed endpoint witnesses, table generation
functions or matrix operations from the formal checker are used here.
"""
from ast import literal_eval
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")

root = Path(__file__).resolve().parent.parent
src = (root / "Impact/Fine/Table.lean").read_text()
T, R, M, _ = map(int, re.search(r"def sc : Scale := ⟨([0-9,]+)by", src)[1].strip(",").split(","))
items = re.findall(r"def cells(\d+) : List Rate := (\[.*?\])", src, re.S)
cells = []
for index, text in items:
    assert int(index) == len(cells)
    cells.extend(literal_eval(text.replace("⟨", "(").replace("⟩", ")")))
assert len(cells) == 1024
x, z, t = [0], [0], [0]
net = volume = square = 0
for start, end, p, a, b, _, _ in cells:
    assert t[-1] == start < end <= T and 0 <= p <= M and min(a,b) >= 0
    q = M-p
    t.append(end)
    x.append(p*a*a-q*b*b)
    z.append(p*a-q*b)
    net += (end-start)*x[-1]
    volume += (end-start)*(p*a*a+q*b*b)
    square += (end-start)*(p*a**4+q*b**4)
assert t[-1] == T and net == 0
A, B = F(square,T*M*R**4), F(volume,T*M*R**2)
assert A+B > F(2,5)
x.append(0)
z.append(0)
dx = [b-a for a,b in zip(x,x[1:])]
dz = [b-a for a,b in zip(z,z[1:])]
H = 10**32
D = 21**4*T**7
C = (16*H)**4
low = high = count = 0
def floor4(u):
    # Integer Newton iteration followed by a proof by multiplication.
    a = 1 << ((u.bit_length()+3)//4)
    while True:
        b = (3*a+u//a**3)//4
        if b >= a:
            assert a**4 <= u < (a+1)**4
            return a
        a = b

for i, a in enumerate(dx):
    for j in range(i):
        coef = a*dz[j]
        x0 = floor4(C*(t[i]-t[j])**7//D)
        low += coef*x0 + min(0,coef)
        high += coef*x0 + max(0,coef)
        count += 1
assert count == 1024*1025//2
lo, hi = [F(w,H*M*M*R**3)/(A+B) for w in (low,high)]
assert F("0.02459460426199") < lo <= hi < F("0.02459460427")
assert hi-lo < F(1,10**26)
def show(x):
    with localcontext() as ctx:
        ctx.prec=31
        return Decimal(x.numerator)/Decimal(x.denominator)
print(f"Net {net}. A = {show(A)}. B = {show(B)}.")
print(f"{count} jump pairs. Maximum duration {max(b-a for a,b in zip(t,t[1:]))}/{T}.")
print(f"Score near {show(lo)}. Exact enclosure width below 1e-26.")
print("Independent 1,024-cell score check passed.")
