"""Finite arithmetic controls for mean-power-products.tex.

All comparisons and determinant calculations below are exact. These
are small examples of the local cancellation and the matrix ranks.
"""

from fractions import Fraction as F
from itertools import product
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


def rows(centers, D, a, extra):
    return [
        (th, i, j, pair)
        for th, i, j, pair in product(
            range(D if extra else 1), range(D), range(D), centers
        )
        if th + a * i + j < D
    ]


def center(t, shift, extra):
    # For equal generators w=z or their inverses w=z^(-1).
    return t + shift, t if extra else 0


def pairs(Y):
    n = 0
    for extra, r in product((False, True), (-1, 1)):
        centers = {center(t, s, extra) for t, s in product(range(2 * Y), (0, r))}
        for p in range(3, Y + 1, 2):
            used = set()
            for t in range(Y, 2 * Y):
                source = center(t - p, r, extra)
                target = center(t, 0, extra)
                assert source in centers and target in centers
                assert target not in used
                assert target[0] - source[0] == p - r and source[0] < target[0]
                assert target[1] - source[1] == p * int(extra)
                used.add(target)
                n += 1
            assert len(used) == Y and 4 * len(used) >= len(centers)
    return n


def grid(Y, D, a, L, extra, r):
    centers = sorted({center(t, s, extra) for t, s in product(range(2 * Y), (0, r))})
    rs = rows(centers, D, a, extra)
    M = lcm(*range(1, L + 1))
    etas = range(L * D + 1) if extra else range(1)
    v = {}
    for e, th, t in product(etas, range(D), range(2 * Y)):
        entry = M**th * jet(additive(e, L), t, th)
        assert int(entry) == entry
        v[e, th, t] = int(entry)

    def columns():
        for x, y, e in product(range(3 * D + 1), range(3 * D + 1), etas):
            yield [
                comb(x, i) * comb(y, j) * v[e, th, t] * pow(2**x * 3**y, m, P)
                for th, i, j, (m, t) in rs
            ]

    assert rank(columns(), len(rs)) == len(rs), (Y, D, a, L, extra, r, len(rs))
    return len(rs)


def mod(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def mul(a, b, m):
    x, y = a
    u, v = b
    return (x * u - y * v) % m, (x * v + y * u) % m


def power(a, k, m):
    v = (1, 0)
    while k:
        if k % 2:
            v = mul(v, a, m)
        k //= 2
        a = mul(a, a, m)
    return v


def add(a, b, m):
    return (a[0] + b[0]) % m, (a[1] + b[1]) % m


def scale(a, x, m):
    return tuple(mod(x * v, m) for v in a)


def unit(x, m):
    # (1+ix)/(1-ix) in Q(i).
    return scale((1 - x * x, 2 * x), F(1, 1 + x * x), m)


def log_principal(p, x, D):
    assert x[0] % p == 1 and x[1] % p == 0
    # Terms j > 4D have order at least j/2 > 2D.
    # Lift x mod p^(4D), retaining at least 2D digits after division by j.
    u = (x[0] - 1, x[1])
    v = (0, 0)
    for j in range(1, 4 * D + 1):
        v = add(
            v,
            scale(power(u, j, p ** (4 * D)), F((-1) ** (j - 1), j), p ** (2 * D)),
            p ** (2 * D),
        )
    return v


def expansion(mu, n):
    # Coefficients of C(x,mu) * x^n in the binomial basis.
    a = [int(j == mu) for j in range(mu + 1)]
    for _ in range(n):
        b = [0] * (len(a) + 1)
        for j, c in enumerate(a):
            b[j] += c * j
            b[j + 1] += c * (j + 1)
        a = b
    return a


def cancellation(p, Y, D, a, L, extra, r):
    assert p <= Y and (not extra or L < p)
    m = p ** (4 * D)
    if r == 1:
        z1, z2 = (p**a - 1, 0), (2, 0)
    else:
        assert p % 4 == 3
        z1, z2 = unit(p**a, m), unit(2, m)
        for z in (z1, z2):
            assert mul(z, (z[0], -z[1]), m) == (1, 0)
    M = lcm(*range(1, L + 1)) if extra else 1
    v = log_principal(p, power(z1, p - r, m), D)
    w = log_principal(p, power(z2, p - r, m), D)
    assert all(t % p**a == 0 for t in v) and all(t % p == 0 for t in w)
    n = 0
    ij = [(th, i, j) for th, i, j, _ in rows([None], D, a, extra)]
    for x, y, eta in ((0, 3, 2), (4, 7, 5), (3, 2, 2 * L), (2, 5, D * L)):
        poly = additive(eta if extra else 0, L)
        base = mul(power(z1, x, m), power(z2, y, m), m)
        for t in range(Y, 2 * Y):
            # The source toric exponent is t-p+r. In the inert
            # case it can equal -1 at the first center.
            if t - p + r < 0:
                assert r == -1 and t == p
                src = (base[0], -base[1])
            else:
                src = power(base, t - p + r, m)
            tgt = power(base, t, m)
            val = {}
            for th, i, j in ij:
                coeff = comb(x, i) * comb(y, j) * M**th * jet(poly, t - p, th)
                assert coeff == int(coeff)
                val[th, i, j] = scale(src, coeff, m)
            for th, i, j in ij:
                u = D - th - a * i - j
                modulus = p ** ((u + 1) // 2)
                result = (0, 0)
                for b in range(u if extra else 1):
                    f = F(comb(th + b, b) * p**b, M**b)
                    for k in range((u - b + a - 1) // a):
                        for l in range(u - b - a * k):
                            q = mul(power(v, k, m), power(w, l, m), m)
                            factor = scale(
                                q, f / (factorial(k) * factorial(l)), modulus
                            )
                            term = (0, 0)
                            for I, c in enumerate(expansion(i, k)):
                                for J, d in enumerate(expansion(j, l)):
                                    if c * d:
                                        term = add(
                                            term,
                                            scale(val[th + b, I, J], c * d, modulus),
                                            modulus,
                                        )
                            result = add(result, mul(factor, term, modulus), modulus)
                coeff = comb(x, i) * comb(y, j) * M**th * jet(poly, t, th)
                assert coeff == int(coeff)
                assert scale(tgt, coeff, modulus) == result
                n += 1
    return n


def constants():
    n = 0
    for b in range(1, 151):
        assert 2 * b * (b + 1) <= 4**b
        assert (b + 1) * (2 * b) ** b < 12**b * factorial(b)
        assert 2 * b * (b + 1) * (2 * b) ** b < 64**b * factorial(b)
        assert 12**b * 2 ** (12 * b) > 64 ** (b + 1)
        assert 12**b * 2 ** (12 * b) > 32 * 64**b
        assert 2 * ((3 * b + 3) // 4) - 1 >= b
        n += 6
    return n


if __name__ == "__main__":
    print("PASS", sum(pairs(Y) for Y in range(2, 121)), "source-target pairs")
    dims = [
        grid(Y, D, a, L, e, r)
        for Y, D, a, L, e, r in product(
            (2, 3), (2, 3), (1, 3), (2, 3), (False, True), (-1, 1)
        )
        if e or L == 2
    ]
    print("PASS", len(dims), "full modular jet ranks, range", min(dims), max(dims))
    for r, field in [(1, "rational"), (-1, "Gaussian")]:
        print(
            "PASS",
            sum(
                cancellation(p, Y, 5, a, L, e, r)
                for p, Y, L in ((3, 5, 2), (5, 7, 3), (7, 8, 2))
                for a, e in product((2, 3), (False, True))
                if r == 1 or p % 4 == 3
            ),
            field,
            "local cancellations",
        )
    print("PASS", constants(), "volume, product-set and rounding bounds")
