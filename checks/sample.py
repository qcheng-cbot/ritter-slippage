"""Sample either certified continuous path at exact rational times.

Run without arguments for tests, or pass "short" or "fine" and a list
of rational times. The sampling code is outside the Lean trust boundary.
"""
import re
import sys
from ast import literal_eval
from bisect import bisect_left
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

text = (Path(__file__).resolve().parent.parent / "Impact/Witness.lean").read_text()
T, R, M, _ = map(int, re.search(r"def sc : Scale := ⟨([0-9,]+)by", text)[1].strip(",").split(","))
rows = [v for s in re.findall(r"def rates\d+ : List Rate := (\[.*?\])", text, re.S)
        for v in literal_eval(s.replace("⟨", "(").replace("⟩", ")"))]
ends = [F(row[1], T) for row in rows]
paths = {
    "short": (2000, F(1, 1000), F(24, 1000), F(49, 10**5), F(6, 10**6)),
    "fine": (10**12, F(1, 10**10), F(24594412, 10**9), F(146, 10**12), F(4, 10**12)),
}


def rate(name, t):
    """Exact rate on any subcell, without generating all of its predecessors."""
    if not 0 < t < 1:
        return F(0)
    n, r = paths[name][:2]
    l, u, d, a, b, _, _ = rows[bisect_left(ends, t)]
    # On a subcell boundary either adjacent formula gives zero.
    x = n * (t*T-l)/(u-l) % 1
    w = F(d, M)
    if x < w:
        sign, z, y = 1, F(a, R), x/w
    elif x > w:
        sign, z, y = -1, F(b, R), (x-w)/(1-w)
    else:
        return F(0)
    g = min(F(1), y/r, (1-y)/r)
    return sign * (z*g)**2


def check(name):
    n, r, s, B, slack = paths[name]
    assert 0 < r < F(1, 2)
    assert (2*F(26, 1000)/n)**3 <= (3*B/4)**4
    assert B+s+slack <= (1-2*r)**2 * F(2459441216, 10**11)
    volume = F(0)
    net = F(0)
    for l, u, d, a, b, _, _ in rows:
        D = F(u-l, T)
        assert 0 < D <= F(26, 1000)
        w = F(d, M)
        for j in [0, n//2, n-1]:
            start = F(l, T)+j*D/n
            for x in [0, w, 1]:
                assert rate(name, start+x*D/n) == 0
            for x, q, z in [(0, w, F(a, R)**2), (w, 1-w, -F(b, R)**2)]:
                if not q:
                    continue
                for y, g in [(r/2, F(1, 2)), (r, 1), (F(1, 2), 1),
                             (1-r, 1), (1-r/2, F(1, 2))]:
                    assert rate(name, start+(x+q*y)*D/n) == z*g**2
        # Each trapezoid squared has area 1 - 4r/3.
        net += D*(1-4*r/3)*(w*F(a, R)**2-(1-w)*F(b, R)**2)
        volume += D*(1-4*r/3)*(w*F(a, R)**2+(1-w)*F(b, R)**2)
    assert net == 0 and volume > 0
    assert len(rows) == 256 and rate(name, F(0)) == rate(name, F(1)) == 0
    print(f"{name} at s={s}, {n} repetitions per cell, net volume {net}.")
    print(f"  Exact samples passed. Guaranteed cost < {-slack*F(2, 5)}.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for key in paths:
            check(key)
    elif len(sys.argv) >= 3 and sys.argv[1] in paths:
        for word in sys.argv[2:]:
            t = F(word)
            print(t, rate(sys.argv[1], t))
    else:
        raise SystemExit("Usage: python3 checks/sample.py [short|fine t1 ...]")
