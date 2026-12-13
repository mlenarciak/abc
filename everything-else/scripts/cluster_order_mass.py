"""Exact finite checks for the cluster argument and order mass estimate.
Run with standard Python 3. No asymptotic conclusion is inferred from samples.
"""

from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm, prod


def vp(x, p):
    x = Q(x)
    assert x
    a, b = abs(x.numerator), x.denominator
    e = 0
    while not a % p:
        a //= p
        e += 1
    while not b % p:
        b //= p
        e -= 1
    return e


def cross(A, B, C):
    return (B[0] - A[0]) * (C[1] - A[1]) - (B[1] - A[1]) * (C[0] - A[0])


def hull(S):
    def chain(S):
        H = []
        for v in S:
            while len(H) >= 2 and cross(H[-2], H[-1], v) <= 0:
                H.pop()
            H.append(v)
        return H[:-1]

    vertices = chain(sorted(S)) + chain(sorted(S, reverse=True))
    assert len(vertices) >= 3
    return vertices


def lattice(P):
    x, y = zip(*P)
    return [
        z
        for z in product(range(min(x), max(x) + 1), range(min(y), max(y) + 1))
        if all(cross(A, B, z) >= 0 for A, B in zip(P, P[1:] + P[:1]))
    ]


def mon(X, a):
    return Q(X[0]) ** a[0] * Q(X[1]) ** a[1]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def matrix_rows(A):
    """Choose original row indices of a maximal independent set."""
    inds = []
    echelon = {}
    for i, row in enumerate(A):
        v = list(row)
        for j, x in enumerate(v):
            if x:
                if j not in echelon:
                    echelon[j] = [Q(y) / x for y in v]
                    inds.append(i)
                    break
                for k in range(j, len(v)):
                    v[k] -= x * echelon[j][k]
    return inds


def block(A, idx):
    return [[row[j] for j in idx] for row in A]


def clusters():
    """Unimodular monomial images of the graph Y=N(X)/D(X)."""
    curves = [
        ([1, 1], [1]),
        ([2, 1], [1, 2]),
        ([3, 0, 1], [1]),
        ([1, 2, 3], [3, 1]),
        ([1, 3, 1], [1, 0, 4]),
        ([3, 1, 0, 1], [2, 1, 1]),
    ]
    ncurve = nminor = nchecks = 0
    for N, D in curves:
        for a, b, c, d in ((1, 0, 0, 1), (0, 1, 1, -3), (2, 1, -1, 0)):
            e = a * d - b * c
            assert abs(e) == 1
            F = {
                (i * a + j * c, i * b + j * d): (-1) ** j * t
                for j, S in enumerate((N, D))
                for i, t in enumerate(S)
                if t
            }
            P = hull(F)
            M = lattice(P)
            L = lattice([add(p, p) for p in P])
            assert len(M) < len(L) <= 12 * len(M)
            dx = max(v[0] for v in P) - min(v[0] for v in P)
            dy = max(v[1] for v in P) - min(v[1] for v in P)
            points = []
            for t in range(1, max(8 * dx * dy, len(L)) + 2):
                X = Q(t + 1, t)
                Y = sum(u * X**i for i, u in enumerate(N)) / sum(
                    u * X**i for i, u in enumerate(D)
                )
                U, V = X ** (d * e) * Y ** (-b * e), X ** (-c * e) * Y ** (a * e)
                assert sum(f * mon((U, V), ij) for ij, f in F.items()) == 0
                points.append((U, V))
            assert len(set(points)) > 8 * dx * dy
            X0 = (Q(2, 3), Q(-9, 2))
            G = {k: v * mon(X0, k) for k, v in F.items()}
            A = [
                [mon((u / X0[0], v / X0[1]), sub(j, L[0])) for j in L]
                for u, v in points[: len(L)]
            ]
            for (u, v), row in zip(points[: len(L)], A):
                check_row_norm((u / X0[0], v / X0[1]), P, L, row)
            B = [[G.get(sub(j, i), 0) for j in L] for i in M]
            assert all(
                sum(x * y for x, y in zip(Row, Rel)) == 0 for Row in A for Rel in B
            )
            ids = matrix_rows(A)
            assert len(ids) + len(M) == len(L)
            A = [A[i] for i in ids]
            nchecks += len(A) * len(B)
            ncurve += 1
            scale = None
            for v in P:
                js = [L.index(add(z, v)) for z in M]
                iset = [i for i in range(len(L)) if i not in js]
                bminor, aminor = det(block(B, js)), det(block(A, iset))
                assert bminor == G[v] ** len(M)
                assert aminor != 0
                t = abs(aminor / bminor)
                if scale is None:
                    scale = t
                assert scale == t
                nminor += 1
    return ncurve, nminor, nchecks


def gauss(n, L):
    def norm(w):
        return w[0] ** 2 + w[1] ** 2

    def dot(u, v):
        return u[0] * v[0] + u[1] * v[1]

    u, v = (L, 0), (n % L, 1)
    while True:
        if norm(u) > norm(v):
            u, v = v, u
        if abs(2 * dot(u, v)) <= norm(u):
            break
        t = round(Q(dot(u, v), norm(u)))
        v = (v[0] - t * u[0], v[1] - t * u[1])
    assert abs(u[0] * v[1] - u[1] * v[0]) == L
    assert 3 * norm(u) * norm(v) <= 4 * L * L
    return u, v


def chi(w):
    return Q(841) ** w[0] * Q(-169) ** w[1]


def det(A):
    B = [list(map(Q, row)) for row in A]
    n = len(B)
    d = Q(1)
    for i in range(n):
        k = next((r for r in range(i, n) if B[r][i]), None)
        if k is None:
            return 0
        if k != i:
            B[i], B[k] = B[k], B[i]
            d *= -1
        d *= B[i][i]
        for j in range(i + 1, n):
            c = B[j][i] / B[i][i]
            for s in range(i, n):
                B[j][s] -= c * B[i][s]
    return d


def moduli(n, bound):
    groups = {}
    F = 1 + 169 * 841**n
    for p in range(2, bound):
        if F % p or any(p % u == 0 for u in range(2, isqrt(p) + 1)):
            continue
        L, z = 1, 841 % p
        while z != 1:
            L += 1
            z = (z * 841) % p
        m = gcd(F, pow(841, L) - 1)
        if L not in groups:
            groups[L] = 1
        groups[L] *= p ** vp(m, p)
    return groups


def benchmark():
    hits = 0
    cases = {}
    seen = 1
    for n in list(range(1, 200)) + [227, 483, 739]:
        for L, m in moduli(n, 2000).items():
            w1, w2 = gauss(n, L)
            U, V = chi(w1), chi(w2)
            assert all((w[0] - n * w[1]) % L == 0 for w in (w1, w2))
            assert pow(841, L, m) == 1 and (169 * pow(841, n, m) + 1) % m == 0
            assert (U - 1).numerator % m == 0 and (V - 1).numerator % m == 0
            assert U != 1 and V != 1
            if L not in cases and L <= 240:
                assert gcd(seen, m) == 1
                seen *= m
                cases[L] = (U, V, m)
            hits += 1
    rows = list(cases.values())
    assert len(rows) >= 20
    pivots = nonzero = 0
    for D1, D2 in [(1, 1), (2, 1), (1, 2)]:
        mon = list(product(range(D1 + 1), range(D2 + 1)))
        N = len(mon) - 1
        for start in range(0, len(rows) - N + 1, N):
            sub = rows[start : start + N]
            cols = [[U**a * V**b for a, b in mon] for U, V, m in sub]
            d0 = det([[x - 1 for x in row[1:]] for row in cols])
            assert d0.numerator % prod(z[2] for z in sub) == 0
            nonzero += d0 != 0
            for k in range(1, N + 1):
                M = [
                    [(row[0] if j == k else row[j]) - row[k] for j in range(1, N + 1)]
                    for row in cols
                ]
                assert det(M) == -d0
                pivots += 1
    assert nonzero
    return hits, len(rows), pivots, nonzero


def lattice_assignments():
    # Allow multiple kernels with the same index, using both generators.
    rows = {}
    other = 0
    for p in range(2, 3000):
        if p in (13, 29) or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        powers = {}
        z = 1
        while z not in powers:
            powers[z] = len(powers)
            z = z * 841 % p
        a = len(powers)
        b, w = 1, pow(-169, -1, p)
        while w not in powers:
            w = w * pow(-169, -1, p) % p
            b += 1
        k = powers[w]
        assert (p - 1) % (a * b) == 0
        assert pow(841, k, p) * pow(-169, b, p) % p == 1
        rows[a, k, b] = rows.get((a, k, b), 1) * p
        other += b > 1
    assert other > 0
    indices = set()
    seen = 1
    for (a, k, b), m in rows.items():
        assert gcd(m, seen) == 1
        seen *= m
        indices.add(a * b)
        assert (chi((a, 0)) - 1).numerator % m == 0
        assert (chi((k, b)) - 1).numerator % m == 0
        h = isqrt(a * b)
        points = [
            (i, j)
            for i in range(-h, h + 1)
            for j in range(h + 1)
            if (i or j) and j % b == 0 and (i - k * (j // b)) % a == 0
        ]
        assert points and (chi(points[0]) - 1).numerator % m == 0
    assert len(indices) < len(rows)
    return len(rows), len(indices), other


def packing():
    # Compute diameters in strongly anisotropic norms and test
    # subset sums of the actual extremal differences.
    total = 0
    for d, scaling in product((1, 2, 3, 4), (1, 7, 10**18)):
        delta = [tuple(j ** (k + 1) % 19 for k in range(d)) for j in range(1, 19)]

        def norm(w, scaling=scaling):
            return sum(abs(a) * scaling**j for j, a in enumerate(w))

        previous = None
        selected = []
        points = delta + [(0,) * d]
        while len(points) > 1:
            w = max(
                (
                    tuple(x - y for x, y in zip(a, b))
                    for a, b in product(points, repeat=2)
                ),
                key=norm,
            )
            if not norm(w):
                break
            if previous is None or 2 * norm(w) <= previous:
                selected.append(w)
                previous = norm(w)
            points.pop(0)
        S = {(0,) * d}
        for v in selected:
            shifted = {tuple(a + b for a, b in zip(w, v)) for w in S}
            assert S.isdisjoint(shifted)
            S |= shifted
        k = len(selected)
        assert k > 0 and len(S) == 2**k <= (4 * k * 18 + 1) ** d
        total += 1
    return total


def projective_size(row):
    # The homogeneous multiplicative height with a unit entry.
    den = lcm(*(x.denominator for x in row))
    assert 1 in row
    return max(abs(x * den) for x in row)


def check_row_norm(X, P, L, row):
    H = max(
        max(abs(t.numerator), t.denominator)
        for t in (mon(X, sub(a, b)) for a, b in product(P, repeat=2))
    )
    assert projective_size(row) <= H**8
    for j in L:
        delta = sub(j, L[0])
        assert all(
            abs(delta[t]) <= 2 * (max(v[t] for v in P) - min(v[t] for v in P))
            for t in range(2)
        )


if __name__ == "__main__":
    print("PASS translated curves, vertex minors, kernel incidences", clusters())
    print(
        "PASS order hits, distinct moduli, reference moves, nonsingular minors",
        benchmark(),
    )

    print(
        "PASS assigned kernels, different indices, primes where eta lies outside the subgroup generated by gamma",
        lattice_assignments(),
    )
    print("PASS subset-sum tests in varying norms", packing())
