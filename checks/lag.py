"""Exact independent arithmetic using only the Python standard library.
Run from the root of the archive. The default test uses every cell.
Optional argument short, medium, long or edge followed by rational times
prints the signed rate for the corresponding continuous witness.
"""
from pathlib import Path
from decimal import Decimal, localcontext, MAX_EMAX, MIN_EMIN, Inexact, Rounded
from fractions import Fraction as Q
from random import Random
import re
import sys

if not __debug__:
    raise SystemExit("Do not use -O")
DIR = Path(__file__).resolve().parents[1] / "Impact" / "Lag"
N = 131072
R = 10 ** 8
M = 14796672679864248477679616
H = 2 ** 94
T = Q(2459461718255, 10 ** 14)
TIGHT = Q(2459461718255046, 10**17)
paths = {
    # repeats, inverse relative taper, fee, F bound, deduction, margin
    "short": (8, 10000, "0.0245", "0.0000685", "0.000016", "0.0000064"),
    "medium": (1000, 100000, "0.02459", "0.00000184", "0.00000175", "0.0000007"),
    "edge": (10 ** 18, 10 ** 16, "0.02459461718255", "2e-17", "40e-17", "16e-17"),
    "long": (10 ** 15, 10 ** 14, "0.0245946171825", "2e-15", "45e-15", "18e-15")
}


def read_rows():
    constants = (DIR / "Constants.lean").read_text()
    assert f"⟨{N},{R},{M},{H}," in constants
    text = (DIR / "Tape.lean").read_text()
    assert re.findall(r"part(\d\d)", text) == [f"{k:02}" for k in range(32)]
    assert "tape.test 384 scale 2459461718255 100000000000000 = true" in text
    for k in range(32):
        raw = (DIR / f"Part{k:02}.lean").read_text()
        chunks = re.findall(r"\(\.chunk 4 0x([0-9a-f]+)\)", raw)
        assert len(chunks) == 256 and raw.count("(.link") == 255
        for chunk in chunks:
            data = bytes.fromhex(chunk)
            assert len(data) == 56 * 16
            for j in range(15, -1, -1):
                a, b = 56 * j, 56 * j + 56
                line = data[a:b]
                yield tuple(int.from_bytes(line[z - d:z], "big") for z, d in
                            ((56, 4), (52, 4), (48, 12), (36, 12), (24, 12), (12, 12)))


def dot(x, z, w, width=120):
    """One signed convolution with exact decimal coefficients.

    To avoid scanning all pairs, read the nearest signed coefficient
    of the product. Every absolute coefficient and the sum of all
    absolute coefficients are < base/4. Lower places change rounding
    by less than 1/4. Higher places are multiples of the base.
    """
    n = len(x)
    assert n == len(z) == len(w) and n > 1
    base = 10 ** width
    assert 4*sum(map(abs, x))*sum(map(abs, z))*sum(map(abs, w)) < base
    def make(v):
        def part(sign):
            return Decimal("".join(str(max(0, sign * a)).zfill(width) for a in v))
        assert max(map(abs, v)) < base
        return part(1) - part(-1)
    with localcontext() as c:
        c.prec = 3*n*width + 8
        c.Emax, c.Emin = MAX_EMAX, MIN_EMIN
        c.traps[Inexact] = c.traps[Rounded] = True
        prod = make(x)*make(z[::-1])*make(w[::-1])
    digits = str(prod.copy_abs()).zfill(width*n)
    assert digits.isdigit()
    i = -(n-1)*width
    v = (int(digits[-n*width:i]) + (digits[i] >= '5')) % base
    if 2*v > base:
        v -= base
    return -v if prod.is_signed() else v


def check():
    rng = Random(1887)
    for n in [2, 3, 7, 16, 31, 99]:
        for _ in range(15):
            x, z, w = ([rng.randint(-40, 40) for _ in range(n)] for _ in range(3))
            v = sum(x[i]*z[j]*w[i-j] for i in range(n) for j in range(i+1))
            assert dot(x, z, w, 12) == v
    print("Direct signed convolution cross-checks 90")
    x, z, w = [], [], []
    q = r = lengths = roots = error = cost = 0
    for i, (a, b, u, p, v, t) in enumerate(read_rows(), 1):
        assert v == q and t == r and 0 <= u <= M
        assert (21*p)**4 * N**7 <= (16*H)**4 * i**7 < (21*(p+1))**4 * N**7
        lag = p-2*q+r
        assert lag >= 2
        q, r = p, q
        xp, xm = u*a*a, (M-u)*b*b
        zp, zm = u*a, (M-u)*b
        x.append(xp-xm)
        z.append(zp-zm)
        w.append(lag)
        cost += (xp+xm)*R**2 + xp*a*a + xm*b*b
        lengths += xp+xm
        roots += zp+zm
        # Exact total correction for high/low weights in the Lean proof.
        error += 2*(xp+xm)*roots
    assert len(x) == N and sum(x) == 0 and 2*N*M*R**4 <= 5*cost
    bound = lengths*roots*(sum(w)+2*N)
    assert bound < 2**384
    print("Balanced cells", len(x), "capacity in bits", bound.bit_length())
    v = dot(x, z, w)
    price = Q(-(v+error)*N*R, H*M*cost)
    assert price > TIGHT > T and price < T + Q(1, 10**15)
    print("Outward score rounded down at 25 decimal places")
    print(f"0.{price*10**25//1:025d}")
    print("Exact price", price)
    print("Strict bound", T)
    for key, (n, h, s, delta, a, margin) in paths.items():
        s, delta, a, margin = map(Q, (s, delta, a, margin))
        assert Q(2, N*n)**3 <= (3*delta/4)**4
        assert delta+s+a <= (1-Q(2,h))**2*(TIGHT if key=="edge" else T)
        assert margin == a*Q(2,5)
        print(key, "OK", "fee", s, "margin", margin)
    rows = {k: row for k, row in enumerate(read_rows()) if k % 733 == 0}
    tests = 0
    for n, h, *_ in paths.values():
        for i, (a, b, u, *_) in rows.items():
            for j in [0, n//2, n-1]:
                for phase, val in [(Q(0), 0), (Q(u,M), 0), (Q(1), 0),
                                   (Q(u, 2*M), Q(a,R)**2 if u else 0),
                                   (Q(M+u, 2*M), -Q(b,R)**2 if u < M else 0),
                                   (Q(u,2*M*h), Q(a,2*R)**2 if u else 0)]:
                    t = (i*n+j+phase)/(N*n)
                    assert rate(t, n, h, rows) == val
                    tests += 1
    print("Continuous schedule checks", tests)


def rate(t, n, h, rows):
    if t <= 0 or t >= 1:
        return Q(0)
    d = t*N*n
    if d.denominator == 1:
        return Q(0)
    j = d//1
    a, b, u = rows[j//n][:3]
    e = (d-j)*M
    if e == u:
        return Q(0)
    if e < u:
        return Q(a, R)**2*min(1, h*min(e, u-e)/u)**2
    return -Q(b, R)**2*min(1, h*min(e-u, M-e)/(M-u))**2


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check()
    else:
        n, h, *_ = paths[sys.argv[1]]
        assert len(sys.argv) >= 3
        ts = [Q(x) for x in sys.argv[2:]]
        ids = {int(t*N) for t in ts}
        rows = {k: row for k, row in enumerate(read_rows()) if k in ids}
        for t in ts:
            print(t, rate(t, n, h, rows))
