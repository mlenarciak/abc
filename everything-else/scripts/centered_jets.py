"""Exact finite checks for the weighted centered-jet proof.

Uses integers and fractions. No external dependencies.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial, gcd, prod


def mod(a, m):
    a = F(a)
    return (a.numerator * pow(a.denominator, -1, m)) % m


def multiply(x, y, d):
    return [sum(x[i] * y[k - i] for i in range(k + 1)) for k in range(d + 1)]


def exponential(g):
    assert g[0] == 0
    a = [F(1)]
    for k in range(1, len(g)):
        a.append(F(sum(i * g[i] * a[k - i] for i in range(1, k + 1)), k))
    return a


def log_p(a, p, k):
    """Iwasawa logarithm of a unit modulo p^k for 2<k<p-1."""
    assert p > k + 1 and a % p
    m = p**k
    w = pow(a, p - 1, m) - 1
    assert w % p == 0
    return mod(
        sum(F((-1) ** (i - 1) * pow(w, i, m), i) for i in range(1, k)) / (p - 1), m
    )


def series(data, p, k, shift):
    """At t=0 expand the product of (a+b*t)^(e+f*t), divided by
    its value there. With shift=False only the centered series is used.
    """
    g = [F(0)] * k
    for a, b, e, f in data:
        if shift:
            g[1] += f * log_p(a, p, k)
        for i in range(1, k):
            c = (-1) ** (i - 1) * F(b, a) ** i / i
            g[i] += e * c
            if i + 1 < k:
                g[i + 1] += f * c
    return exponential(g)


def numeric_jets():
    # 2^3 + 17 = 5^2. The exponents and the bases move simultaneously.
    tests = directions = 0
    for p in (23, 29, 31, 37, 43):
        k = 16
        m = p**k
        for a, b, c, d, e, f in (
            (1, 1, 1, 0, 1, 0),
            (0, 0, 0, 0, 1, 1),
            (1, 2, 0, 0, 0, 0),
            (0, 0, 1, 1, 0, 0),
            (3, 1, 2, -1, 1, 1),
            (2, 1, -1, 1, 0, 0),
        ):
            left = [(2, a, 3, b), (5, e, -2, -f)]
            right = [(17, c, 1, d), (5, e, -2, -f)]
            cols = []
            for rows in (left, right):
                actual = series(rows, p, k, True)
                center = series(rows, p, k, False)
                assert all(mod(x - y, p) == 0 for x, y in zip(actual, center))
                cols.append([mod(t, p) for t in center[1:]])
                for j in (1, 2, 4, 9):
                    delta = p * p * (p - 1) * j
                    true = (
                        prod(
                            pow(z + h * delta, r + s * delta, m) * pow(z, -r, m)
                            for z, h, r, s in rows
                        )
                        % m
                    )
                    approx = (
                        sum(mod(x, m) * pow(delta, i, m) for i, x in enumerate(actual))
                        % m
                    )
                    assert true == approx
                    tests += 1
            X, Y = cols
            rank_two = any(
                (x * Y[j] - y * X[j]) % p for x, y in zip(X, Y) for j in range(len(X))
            )
            if rank_two or (any(X) != any(Y)) or (X == Y and any(X)):
                assert any((8 * x + 17 * y) % p for x, y in zip(X, Y))
                directions += 1
    print(
        "Centered reductions and lifted Taylor evaluations",
        tests,
        "usable directions",
        directions,
    )


def index(d, s):
    if s == 0:
        yield ()
    else:
        for i in range(d):
            for a in index(d - i, s - 1):
                yield (i,) + a


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                h = pow(v[j], -1, p)
                pivots[j] = [h * x % p for x in v]
                break
            v = [(x - v[j] * a) % p for x, a in zip(v, pivots[j])]
    return len(pivots)


def truncations():
    tested = 0
    for p in (5, 11, 19):
        # G(X,Y) = X^u-Y^v times a nonconstant unit.
        for u, v in ((1, 2), (2, 3), (3, 2), (3, 4)):
            h = min(u, v)
            for K in (5, 7, 10):
                mons = list(index(K, 2))
                loc = {a: i for i, a in enumerate(mons)}
                rows = []
                for i, j in index(K - h, 2):
                    row = [0] * len(mons)
                    for x, y, a in ((u, 0, 1), (0, v, -1)):
                        for b, c, d in ((0, 0, 1), (1, 0, p), (0, 1, -1), (3, 2, 2)):
                            key = (i + x + b, j + y + c)
                            if key in loc:
                                row[loc[key]] += a * d
                    rows.append(row)
                assert len(rows) == rank(rows, p) == comb(K - h + 1, 2)
                assert len(mons) - len(rows) <= h * K
                for j in range(1, 8):
                    X, Y = (p * j) ** v, (p * j) ** u
                    points = [X**x * Y**y for x, y in mons]
                    assert all(
                        sum(a * b for a, b in zip(row, points)) % p**K == 0
                        for row in rows
                    )
                    tested += len(rows)
    print("Truncated multiple congruences", tested)


def weighted_boxes():
    cases = 0
    for N in list(range(1, 18)) + [22, 27, 42]:
        r = comb(N + 3, 3) + 3
        for L in (
            [2] * N,
            [17] * (N - 1) + [2**60],
            [2 ** (i % 4 + 1) * (i + 1) for i in range(N)],
        ):
            T = r * (64 * N) ** N * prod(L)
            for s in range(1, N + 1):
                K = 16 * T
                box = prod(1 + T // (s * b) for b in L[:s])
                rnk = r * comb(K + s - 2, s - 1)
                assert box * s**s * prod(L[:s]) >= T**s
                assert K + s <= 17 * T
                assert rnk <= r * (17 * T) ** (s - 1)
                assert 4 * r * (17 * T) ** (s - 1) < box
                assert box.bit_length() <= T
                assert sum(T // (s * b) for b in L[:s]) <= T
                # A crude upper bound for log(MB)+T log T.
                assert 4 + 2 * box.bit_length() + T + T * T.bit_length() <= T * T
                cases += 1
    print("Weighted box counts", cases)


def derivative_checks():
    # The full space of cubics. Multiplying rows by factorials is
    # harmless at the prime used here.
    count = 0
    for N in range(1, 8):
        v = list(index(4, N))
        assert len(v) == comb(N + 3, 3)
        rows = [
            [
                prod(
                    factorial(i) * comb(j, i) * (k + 3) ** (j - i) if i <= j else 0
                    for k, (i, j) in enumerate(zip(a, b))
                )
                for b in v
            ]
            for a in v
        ]
        assert rank(rows, 101) == len(v)
        count += len(v)
    print("Cubic Taylor rows", count)
    cases = 0
    # f+g=1 at lambda=-f/g and a general affine dependence g=A f+B.
    for e, A, B, y, t in product(
        range(1, 6), (-3, -1, 1, 2), (-2, 1, 3), range(1, 8), range(1, 8)
    ):
        f, g = y**e, A * y**e + B
        if g == 0:
            continue
        kap = F(A * f, g)
        du, dv = F(e, y), F(A * e * y ** (e - 1), g)
        dk = (1 - kap) * dv
        U, V = F(t**e, f), F(A * t**e + B, g)
        assert V == 1 - kap + kap * U
        a, b = dk + kap * (dv - du), dk - (1 - kap) * dv
        assert a * U == b and a * V == (1 - kap) * a + kap * b
        assert kap * F(g, f) == A
        if A == -1 and B == 1:
            assert kap == F(-f, g)
        cases += 1
    print("Affine quotients and slope recovery", cases)

    # Rational logarithmic derivative of a quotient with both
    # coefficients affine in the second point.
    count = 0
    for x, y, t in product(range(2, 11), repeat=3):
        a, b = x + t * y, 1 + y + t * x
        da, db = t, 1
        H = F(b, a)
        omega = F(da, a) - F(db, b)
        assert H * da - a * H * omega == db
        assert a * db - b * da + a * b * omega == 0
        count += 1
    print("Cubic elimination identities", count)


def separated_pairs():
    """Check both denominator divisibilities, including reversed ratios."""
    count = 0
    triples = [(a, c) for c in range(2, 44) for a in range(1, c) if gcd(a, c) == 1]
    for (a, c), (b, d) in product(triples, repeat=2):
        if (a, c) == (b, d):
            continue
        r = F(a * d, b * c)
        s = F((c - a) * d, (d - b) * c)
        cross = r.numerator * s.denominator - s.numerator * r.denominator
        assert cross and cross % c == 0 and cross % d == 0
        assert abs(cross) <= max(r.numerator, r.denominator) * max(
            s.numerator, s.denominator
        )
        count += 1
    print("Primitive denominator separations", count)


def dependent_bases():
    """Two independent exponent changes in the kernels of two characters.

    For a fixed integer C the bases are x, Kx, x+C, Q(x+C), C.
    The actual two ratios are K^i times x/C and Q^j times (x+C)/C.
    All selected x are integral, with one common C for each grid.
    """
    from math import lcm

    def monomial(z, exponent):
        return prod(F(b) ** e for b, e in zip(z, exponent, strict=True))

    count = 0
    for K, Q in ((2, 3), (2, 4), (5, 6), (9, 3), (6, 6)):
        params = [
            (i, j, (1 - F(Q) ** j) / (K**i + F(Q) ** j))
            for i in range(1, 7)
            for j in range(-6, 0)
        ]
        C = lcm(*(x.denominator for _, _, x in params))
        data = []
        for i, j, r in params:
            x = int(C * r)
            assert x == C * r and x > 0
            z = (x, K * x, x + C, Q * (x + C), C)
            u, v = (1 - i, i, 0, 0, -1), (0, 0, 1 - j, j, -1)
            a, b = monomial(z, u), monomial(z, v)
            assert a + b == 1
            kap = F(x, x + C)
            data.append((i, j, z, u, v, a, b, kap))
        for i, j, z, u, v, a, b, kap in data:
            for ii, jj, Z, U, V, A, B, k0 in data:
                assert a == monomial(z, U) * F(K) ** (i - ii)
                assert b == monomial(z, V) * F(Q) ** (j - jj)
                assert monomial(z, V) / B == (1 - k0) / (1 - kap)
                assert monomial(z, U) / A == (kap / k0) * (1 - k0) / (1 - kap)
                assert monomial(Z, u) / A == F(K) ** (i - ii)
                assert monomial(Z, v) / B == F(Q) ** (j - jj)
                count += 1
    print("Dependent-base factorizations and affine ratios", count)


def uniform_constants():
    """Track the growth of the Taylor entries and the number of choices."""
    count = 0
    for N in range(3, 73, 3):
        r = comb(N + 3, 3) + 3
        for L in ([2] * N, [100] * N, [2] * (N - 1) + [2**300]):
            T = r * (64 * N) ** N * prod(L)
            assert 12 * r * N * T < T * T
            assert (2 * N * 6 * r * N * T).bit_length() <= T
            # A bound on the sizes of powers, Jacobian minors, and derivations
            # in terms of the weighted logarithmic norm ell.
            jac = N * (6 * T + T.bit_length()) + factorial(N).bit_length()
            assert jac <= 8 * N * T
            W = jac + sum(L)
            assert W <= 9 * N * T
            op = W + (2 * N * 6 * r * N * T).bit_length()
            assert op <= 10 * N * T
            g = max(L) + N.bit_length()
            increment = W + op + max((2 * r).bit_length(), g) + 2
            assert increment <= 32 * N * T
            assert 2 * increment * r + 1 <= 65 * r * N * T
            assert W + 2 * increment * r + 1 <= 74 * r * N * T
            assert T * T > 4 * (74 * r * N * T + 2 * r * (2 * r).bit_length())
            assert 100 * 130 * r * N * T < 2**16 * r * N * T
            assert 31 ** (2 * N // 3) <= T
            assert 3 * (r + 1) ** (2 * N) * T ** (2 + 6 * N) <= T ** (10 * N)
            assert 2**N * (
                T ** (12 * N) + (1 + (r + 1) ** N) * T ** (2 * N + 3)
            ) <= T ** (16 * N)
            # Counting the last isolated branch only needs the exponent comparison.
            assert 16 * N * N + 2 * N <= 32 * N * N
            count += 1
    print("Explicit dimension and size budgets", count)


if __name__ == "__main__":
    numeric_jets()
    truncations()
    weighted_boxes()
    derivative_checks()
    separated_pairs()
    dependent_bases()
    uniform_constants()
    print("PASS")
