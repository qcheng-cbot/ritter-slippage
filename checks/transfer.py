"""Independent integer stress tests for Appendix A.

These are examples for the analytic bounds. The proof for all inputs is in Lean.
Run with Python >= 3.10 in a normal interpreter (no -O).
"""
from functools import lru_cache
from math import factorial, isqrt
from random import Random

assert __debug__


@lru_cache(None)
def coefficients(m):
    # Expanded binomial coefficients with the common denominator 4^m m!.
    c, product = [], 1
    for j in range(m + 1):
        c.append(product * 4 ** (m - j) * (factorial(m) // factorial(j)))
        product *= 4 * j - 7
    assert c[1] * 4 == -7 * c[0] and c[2] * 32 == 21 * c[0]
    return c


def scaled_polynomial(m, num, den):
    # Here u = num/den equals the product of the two relative factors.
    assert den > 0 and 0 <= 2 * num <= den
    c = coefficients(m)
    if num == 0:
        return 1, 1
    s, power = c[-1], 1
    for h in c[-2::-1]:
        power *= den
        s = s * num + h * power
    assert 0 < s <= power * c[0]
    return s, power * c[0]


def bracket(j, n, scale):
    # Integer enclosure of scale * 16/21 * (j/n)^(7/4).
    a, b = (16 * scale)**4 * j**7, 21**4 * n**7
    t = isqrt(isqrt(a // b))
    assert b * t**4 <= a < b * (t + 1)**4
    return t, t + 1


@lru_cache(None)
def corner(k, x, d):
    n, m = 16**k, 32 * (k + 1)
    assert 0 <= x <= n and 0 <= d <= n
    a = (1 << (d - 1).bit_length()) if d else 0
    assert d <= a <= min(2*d, n)
    assert a == 0 or a < 2*d
    denom = x + a
    num = a - d
    if denom == 0:
        assert x == d == num == 0
        denom = 1
    q, r = scaled_polynomial(m, num, denom)
    scale = 1 << (m + 32)
    l, h = bracket(x + d, n, scale)
    u, v = bracket(x + a, n, scale)
    # Outward enclosures for direct minus compressed, in scale units.
    low = (l*r - v*q) // r
    high = -((u*q - h*r) // r)
    assert -(72 << 32) <= low <= high <= (72 << 32)
    return low, high


def rectangle(k, p, i, j):
    assert 0 <= j < p <= i < 16**k
    # Use endpoints of actual time cells and the sign from integration.
    low = high = 0
    for t, u, sign in [(i+1,j,1), (i,j,-1), (i+1,j+1,-1), (i,j+1,1)]:
        l, h = corner(k, t-p, p-u)
        low += l if sign == 1 else -h
        high += h if sign == 1 else -l
    assert -(288 << 32) <= low <= high <= (288 << 32)


def budget(k):
    n, m = 16**k, 32 * (k + 1)
    M = 16 * n**7
    D = 1 << m
    assert D == 2**32 * n**8
    R = (4*k + 2) * (m + 1)
    H = 2*n*(M+2) + n**2 + 2*n
    S = 2*(H+2)*D + 1
    assert S <= D**2
    assert R <= 200*n
    assert 4 * n**4 * (3 + 576*n**2 + 108*n*R) <= D
    assert 14 + 2*R <= 256*(k+1)**2
    # Bound log2 from above by rounding each factor up to a power of two.
    ceil_log = lambda x: (x - 1).bit_length()
    e = ceil_log(n) + 6*ceil_log(M+1) + 1 + 2*ceil_log(n*M+1) + (2+R)*ceil_log(S)
    assert e <= 8192*(k+1)**3
    if k <= 5:
        actual = n*(M+1)**6 * 2*(n*M + 1)**2 * S**(2+R)
        assert ceil_log(actual) <= e
        print('k =', k, 'rounded-up log2 of the unsimplified budget =', ceil_log(actual))


def main():
    rng = Random(404030)
    count = 0
    for k in range(65):
        budget(k)
    for k in range(10):
        n = 16**k
        if k <= 1:
            for x in range(n+1):
                for d in range(n+1):
                    corner(k, x, d)
            for p in range(1, n):
                for i in range(p, n):
                    for j in range(p):
                        rectangle(k, p, i, j)
                        count += 1
        else:
            # Test jumps at powers of two, the shared endpoint, and the
            # most extreme relative factor, just below one half.
            for e in range(4*k + 1):
                for d in [(1 << e) - 1, 1 << e, (1 << e) + 1]:
                    if d <= n:
                        for x in [0, 1, n-d]:
                            corner(k, x, d)
            for _ in range(80):
                p = rng.randrange(1,n)
                i = rng.randrange(p,n)
                j = rng.randrange(p)
                rectangle(k, p, i, j)
                rectangle(k, p, p, p-1)
                count += 2
    print(corner.cache_info().currsize, 'distinct corners checked,', count, 'rectangle tests.')
    print('All compression and count stress tests passed.')


if __name__ == '__main__':
    main()
