"""Exact finite controls for prime-factors-across-two-scales.tex. Python 3 standard library.
The written proof uses these identities and counting estimates.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, gcd, isqrt


def probabilities(r, total):
    for a in product(range(total + 1), repeat=r):
        if sum(a) == total:
            yield tuple(F(x, total) for x in a)


def profile(f, g):
    n = len(f)
    overlap = sum(map(min, f, g))
    xi = sum(min(a * d, b * c) for a, b in zip(f, g) for c, d in zip(f, g))
    assert overlap**2 <= xi <= 1

    order = sorted(range(n), key=lambda i: (g[i] == 0, f[i] / g[i] if g[i] else 0))
    x, y = F(0), F(1)
    twice_area = F(0)
    corners = [(x, y)]
    for i in order:
        h = sum(max(f[i] * d, g[i] * c) for c, d in zip(f, g))
        assert x * f[i] + y * g[i] == h
        X, Y = x + g[i], y - f[i]
        twice_area += y * X - x * Y
        assert y * X - x * Y == h
        x, y = X, Y
        corners.append((x, y))
    assert (x, y) == (1, 0)
    assert twice_area + xi == 2

    # An independent support computation via all segment endpoint sums.
    for mask in product((0, 1), repeat=n):
        u = sum(z * d for z, d in zip(mask, g))
        v = sum((1 - z) * c for z, c in zip(mask, f))
        assert u + v <= twice_area
        for a, b in zip(f, g):
            assert a * u + b * v <= max(a * x + b * y for x, y in corners)
    return twice_area / 2


def lattice(f, g, K, L):
    n = len(f)
    h = [sum(max(a * d, b * c) for c, d in zip(f, g)) for a, b in zip(f, g)]
    A = sum(h) / 2
    support = []
    for u in range(K + 1):
        for v in range(L * K + 1):
            if all(f[i] * u + g[i] * F(v, L) <= K * h[i] for i in range(n)):
                support.append((u, v))
    assert abs(len(support) - A * K * K * L) <= (K + 1) * (L + 1)
    assert (
        sum(max(a * u + b * F(v, L) for u, v in support) for a, b in zip(f, g))
        <= 2 * A * K
    )
    for sigma in [F(1, 2), F(2, 3), F(4, 5), F(1)]:
        cap = 2 * A * K + 1
        assert all(u + sigma * F(v, L) <= cap for u, v in support)
        triangle = sum(int((cap - u) * L / sigma) + 1 for u in range(int(cap) + 1))
        assert abs(triangle - cap**2 * L / (2 * sigma)) <= (cap + 1) * (2 * L + 1)
        for d in range(2, 6):
            if 6 <= K * (d * sigma - 2 * A):
                assert 3 * K <= 2 * sigma * d * A * K * K - cap**2


def binom(z, k):
    out = F(1)
    for i in range(k):
        out = out * (z - i) / (i + 1)
    return out


def jets():
    # At X^i, compare (1+X)^r binom(theta_X,r) of X^v(1+X)^z
    # with its cleared product-rule expansion.
    count = 0
    for d in range(2, 7):
        for e in range(1, d):
            z = -F(e, d)
            series = [binom(z, i) for i in range(24)]

            assert all(
                (c * d ** (2 * i)).denominator == 1 for i, c in enumerate(series)
            )
            for r, v, i in product(range(7), range(7), range(18)):
                lhs = sum(
                    comb(r, s) * comb(i - s, r) * series[i - v - s]
                    for s in range(r + 1)
                    if i >= v + s
                )
                rhs = sum(
                    series[k] * comb(v, r - k) * comb(r - k, s) * series[i - v - k - s]
                    for k in range(r + 1)
                    for s in range(r - k + 1)
                    if i >= v + k + s
                )
                assert lhs == rhs
                count += 1
    return count


def pell():
    count = 0
    for n in range(1, 21):
        U = 13 * 29**n
        F0 = U * U + 1
        for p in (1, 5, 13, 17, 29, 37, 41, 53, 61, 73, 89):
            if F0 % (p * p):
                continue
            m = F0 // (p * p)
            assert gcd(m, 29) == 1
            for A, B in product((1, 2, 29, 39, 58, 841, 1682), repeat=2):
                delta = m * B * B - A * A
                assert delta
                fast = F(F0, U * U)
                for slow in (F(m * B * B, A * A), F(A * A, m * B * B)):
                    rat = fast / slow
                    assert isqrt(rat.numerator) ** 2 == rat.numerator
                    assert isqrt(rat.denominator) ** 2 == rat.denominator
                    count += 1
    return count


def main():
    prof_count = 0
    lattice_count = 0
    for r, total in ((2, 5), (3, 3), (4, 2)):
        for f, g in product(list(probabilities(r, total)), repeat=2):
            profile(f, g)
            prof_count += 1
            if (prof_count % 3) == 0:
                lattice(f, g, 5, 6)
                lattice_count += 1
    print(
        "PASS",
        prof_count,
        "ordered distribution pairs,",
        lattice_count,
        "lattice arrays,",
        jets(),
        "divided derivative checks,",
        pell(),
        "Pell squareclass checks.",
    )


if __name__ == "__main__":
    main()
