"""Exact step-function checks for Appendix B.5, independent of the Lean code.

Use integer-width intervals and rational heights. Integrate squared sliding
windows directly and compare the weighted result with rectangle integration.
Keep each length d^(7/4) as a formal symbol, avoiding all numerical powers.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O")


def windows(f, h):
    # At a fixed width the window integral is continuous piecewise affine.
    n = len(f)
    totals = [0]
    for value in f:
        totals.append(totals[-1] + value)

    def primitive(x):
        if x <= 0:
            return Q(0)
        if x >= n:
            return Q(totals[-1])
        return totals[int(x)] + f[int(x)] * (x - int(x))

    knots = sorted(set(range(n + 1)) | {i - h for i in range(n + 1)})
    levels = [primitive(x + h) - primitive(x) for x in knots]
    out = Q(0)
    for x, y, a, b in zip(knots, knots[1:], levels, levels[1:]):
        out += (y - x) * (a*a + a*b + b*b) / 3
    return out


def band(f, d):
    # Between integer widths the knot ordering is fixed. The affine
    # lengths and endpoint values above give a polynomial of degree <= 3.
    xs = [d + Q(i, 5) for i in range(1, 5)]
    coeff = [Q(0)] * 4
    for x in xs:
        row = [windows(f, x)]
        for y in xs:
            if y != x:
                row = [(a - y*b)/(x-y) for a, b in zip([0]+row, row+[0])]
        coeff = [a + b for a, b in zip(coeff, row)]
    for t in (Q(d), d + Q(3, 7), Q(d+1)):
        assert windows(f, t) == sum(c*t**i for i, c in enumerate(coeff))
    return coeff


def compare(f):
    n = len(f)
    p = [band(f, d) for d in range(n+1)]
    # Integrability at both ends of the length integral.
    assert p[0][:2] == [0, 0] and p[n][2:] == [0, 0]
    assert p[0][2] == sum(x*x for x in f)
    assert p[n][1] == sum(f)**2
    corners = [0]*(n+1)
    for i, x in enumerate(f):
        for j, y in enumerate(f):
            corners[abs(i+1-j)] += x*y
            corners[abs(i-j-1)] += x*y
            corners[abs(i-j)] -= 2*x*y
    for d in range(1, n+1):
        # Integrate each band against h^(-9/4). The boundary terms at
        # d have power d^(k-5/4) = d^(k-3) * d^(7/4).
        weighted = Q(5, 16) * sum(
            (p[d-1][k]-p[d][k]) * Q(d)**(k-3) / (k-Q(5, 4))
            for k in range(4))
        direct = Q(16, 21)*corners[d]
        assert weighted == direct, (f, d, weighted, direct)
    return n


def main():
    cases = [p for n in range(1, 5) for p in product((-1, 0, 1), repeat=n)]
    rnd = Random(20261226)
    for n in (5, 8, 12):
        for _ in range(10):
            cases.append([Q(rnd.randint(-11, 11), rnd.randint(1, 7)) for _ in range(n)])
    total = sum(map(compare, cases))
    print(f"{len(cases)} profiles, {total} exact radical coefficients.")
    print("All window checks passed.")


if __name__ == "__main__":
    main()

