"""Exact finite controls for weighted-jets-and-orders.tex.

The asymptotic geometric interpolation criterion is a written proof.
The small matrices here test additive jet evaluation, denominators,
the triangular row transformation and the scalar Taylor cutoff.
"""

from fractions import Fraction as F
from itertools import pairwise, product
from math import comb, factorial, lcm

P = 1000000007


def poly_mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def binomial(k):
    a = [F(1)]
    for j in range(k):
        a = poly_mul(a, [-F(j, j + 1), F(1, j + 1)])
    return a


def additive(eta, L):
    a = binomial(eta % L)
    for _ in range(eta // L):
        a = poly_mul(a, binomial(L))
    assert len(a) == eta + 1 and a[-1]
    return a


def jet(a, t, i):
    return sum(x * comb(j, i) * t ** (j - i) for j, x in enumerate(a) if j >= i)


def denominator_checks():
    n = 0
    for L in range(1, 11):
        M = lcm(*range(1, L + 1))
        m = 2 * L + 3
        for eta in range(2 * L + 3):
            a = additive(eta, L)
            assert sum(map(abs, a)) <= (6 * m // L + 1) ** (eta + L)
            for t, i in product((0, 1, L, m - 1), range(eta + 2)):
                c = M**i * jet(a, t, i)
                assert c.denominator == 1
                assert abs(c) <= M**i * (6 * m // L + 1) ** (eta + L)
                n += 1
    return n


def rank(columns, n):
    piv = {}
    for col in columns:
        v = [x % P for x in col]
        for j in range(n):
            if not v[j]:
                continue
            if j in piv:
                m = v[j]
                u = piv[j]
                v[j:] = [(a - m * b) % P for a, b in zip(v[j:], u[j:])]
                continue
            d = pow(v[j], -1, P)
            piv[j] = [a * d % P for a in v]
            break
        if len(piv) == n:
            break
    return len(piv)


def rows(m, D, a):
    return [
        (th, i, j, t)
        for th, i, j, t in product(range(D), range(D), range(D), range(m))
        if th + a * i + j < D
    ]


def grid(m, D, a, L):
    rs = rows(m, D, a)
    M = lcm(*range(1, L + 1))
    v = {
        (e, th, t): int(M**th * jet(additive(e, L), t, th))
        for e, th, t in product(range(L * D + 1), range(D), range(m))
    }

    def columns():
        for x, y, e in product(range(D + 1), range(2 * D + 1), range(L * D + 1)):
            yield [
                comb(x, i) * comb(y, j) * v[e, th, t] * pow(2**x * 3**y, t, P)
                for th, i, j, t in rs
            ]

    assert rank(columns(), len(rs)) == len(rs)
    return len(rs)


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def log_principal(p, e, N):
    x = F(p**e)
    return (
        sum(mod((-1) ** (j - 1) * x**j / j, p**N) for j in range(1, 2 * N + 2)) % p**N
    )


def local(p, D, L, m, a):
    # Deep Z_1=1+p^(ma), low Z_2=1+p (or 1+4 at p=2).
    # Check with a stricter Taylor cutoff R than needed on the small test.
    # This test checks values before and after the row change, not the
    # asymptotic ratio of the dimensions of their spans.
    e = 1 if p > 2 else 2
    R = 12
    T = 4
    N = min(R, m * T) // 4
    modulus = p**N
    M = lcm(*range(1, L + 1))
    v = log_principal(p, e, N + R)
    w = log_principal(p, m * a, N + R)
    n = 0
    for x, y, eta in ((0, 3, 2), (4, 7, 5), (3, 2, 2 * L), (2, 5, D * L)):
        poly = additive(eta, L)
        low = [F((v * y) ** b, factorial(b)) for b in range(R)]
        high = [F((w * x) ** b, factorial(b)) for b in range((T + a - 1) // a)]
        combined = poly_mul(poly, low)
        assert len(combined) == eta + R
        expr = pow(1 + p ** (m * a), x, modulus) * pow(1 + p**e, y, modulus)
        orig = {}
        for th, i, j, t in rows(m, D, a):
            z = mod(pow(expr, t, modulus) * jet(poly, t, th) * M**th, modulus)
            orig[th, t] = z
            direct = mod(
                sum(orig[th - b, t] * M**b * low[b] for b in range(th + 1)), modulus
            )
            hi = sum(h * t**nu for nu, h in enumerate(high))
            scalar = mod(M**th * jet(combined, t, th) * hi, modulus)
            assert direct == scalar
            # Expand the polynomial binom(y,j)y^b in the binomial basis.
            changed = 0
            for b in range(th + 1):
                diff = [comb(q, j) * q**b for q in range(j + b + 1)]
                expansion = 0
                for l in range(j + b + 1):
                    assert th - b + a * i + l < D
                    expansion += comb(y, l) * diff[0]
                    diff = [b1 - b0 for b0, b1 in pairwise(diff)]
                assert expansion == comb(y, j) * y**b
                changed += orig[th - b, t] * M**b * F(v**b, factorial(b)) * expansion
            assert (
                mod(comb(x, i) * changed, modulus)
                == (comb(x, i) * comb(y, j) * scalar) % modulus
            )
            n += 1
    return n


def constants():
    n = 0
    for k in range(1, 91):
        for d in (1, k, k // 2 + 1):
            for m in ((2**25 * k**2 + 1), (2**26 * k**2 + 239), (2**50 * k**3)):
                L = m // (2**20 * k**2)
                assert L >= 32 and L * 2**21 * k**2 >= m
                assert L * 2**25 * k**2 >= 12 * m
                assert 24 * k * L * 4096 * k * 2 <= m
                assert 2 * (d + 1) * (L + F(m, 32 * k)) < F(m, 2)
                n += 1
    return n


if __name__ == "__main__":
    print("PASS", denominator_checks(), "integer derivative checks")
    dims = [
        grid(m, D, a, L) for m, D, a, L in product((1, 2, 3), (2, 3, 4), (1, 3), (1, 2))
    ]
    print("PASS", len(dims), "full modular jet ranks, range", min(dims), max(dims))
    print(
        "PASS",
        sum(local(p, 5, L, 4, a) for p, L, a in product((2, 3, 5, 7), (2, 3), (2, 3))),
        "local row and truncation checks",
    )
    print("PASS", constants(), "cutoff and cost checks")
