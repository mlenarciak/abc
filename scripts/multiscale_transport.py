"""Exact finite checks of two projections with Laurent poles.

For R^3 = P(X), M=XYZ use the three branches
    M (R + A R^2)
as R ranges over the three roots.  Their differences have the common
factor M and the inverse Vandermonde has nontrivial poles.  The rows
of powers 0,1,2 factor as (1,R,R^2) B with
    B = [[1, 0, 2 A P M^2], [0,M,A^2 P M^2], [0,A M,M^2]].
Since P does not involve Y,Z, the transports are rational matrices
B_fixed^{-1} B_free even though the function field is cubic.
Both projections force gaps by solving rational linear equations on
the input.  The checks compare retained terms with *unexpanded*
matrix products.  These are finite algebra tests, not proofs of
the asymptotic interpolation or arithmetic estimates.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import lcm

O = (0, 0, 0)


def plus(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def weight(a, h):
    return a[0] * h[0] + a[1] * h[1] + a[2] * h[2]


def add(*args):
    out = defaultdict(int)
    for p in args:
        for a, v in p.items():
            out[a] += v
    return {a: v for a, v in out.items() if v}


def mul(*args):
    out = {O: 1}
    for p in args:
        acc = defaultdict(int)
        for a, v in out.items():
            for b, w in p.items():
                acc[plus(a, b)] += v * w
        out = {a: v for a, v in acc.items() if v}
    return out


def scale(p, c):
    return {a: c * v for a, v in p.items() if c * v}


def column_sum(cols):
    cols = list(cols)
    return [add(*(c[i] for c in cols)) for i in range(3)]


def subtract(a, b):
    return [add(u, scale(v, -1)) for u, v in zip(a, b)]


def nonzero(a):
    return any(a)


def least(a, h):
    return min(weight(b, h) for p in a for b in p)


def monomial_inv(p):
    ((a, v),) = p.items()
    return {tuple(-x for x in a): F(1, v)}


def specialize(p, replacements):
    out = defaultdict(int)
    for a, v in p.items():
        b = list(a)
        for i, t in replacements.items():
            v *= t ** b[i]
            b[i] = 0
        out[tuple(b)] += v
    return {a: v for a, v in out.items() if v}


def apply(B, column):
    A, M, P = B
    c0, c1, c2 = column
    m1, m2 = mul(M, c1), mul(M, M, c2)
    return [
        add(c0, scale(mul(A, P, m2), 2)),
        add(m1, mul(A, A, P, m2)),
        add(mul(A, m1), m2),
    ]


def inverse_terms(B, r):
    A, M, P = B
    MI = monomial_inv(M)
    delta = add({O: 1}, scale(mul(A, A, A, P), -1))
    v2 = add(r[2], scale(mul(A, r[1]), -1))
    v1 = add(r[1], scale(mul(A, A, P, r[2]), -1))
    v0 = add(mul(delta, r[0]), scale(mul(A, P, v2), -2))
    ans = [v0, mul(MI, v1), mul(MI, MI, v2)]
    assert apply(B, ans) == [mul(delta, u) for u in r]
    return ans, delta


def truncate_div(p, delta, h, cap):
    # Compute p/delta on all weights <=cap. Processed variables
    # have zero weight here, making the strip an identity in them.
    c = delta[O]
    tail = {a: -F(v, c) for a, v in delta.items() if a != O}
    assert all(weight(a, h) > 0 for a in tail)
    out = defaultdict(int)
    cur = {a: F(v, c) for a, v in p.items() if weight(a, h) <= cap}
    while cur:
        for a, v in cur.items():
            out[a] += v
        nxt = defaultdict(int)
        for a, v in cur.items():
            for b, w in tail.items():
                u = plus(a, b)
                if weight(u, h) <= cap:
                    nxt[u] += v * w
        cur = {a: v for a, v in nxt.items() if v}
    return {a: v for a, v in out.items() if v}


def project(data, label_columns, stage, allow_gaps=False):
    h, W, N, gap, matrices = data
    coord = 2 - stage
    hfree = tuple(t if i < coord else 0 for i, t in enumerate(h))
    parted = defaultdict(lambda: [{}, {}, {}])
    for label, col in label_columns.items():
        for i, p in enumerate(col):
            for a, v in p.items():
                b = max(0, a[coord] * h[coord] // W)
                parted[label + (b,)][i][a] = v
    result, strip = {}, {}
    for label, col in parted.items():
        cap = (N - sum(label)) * W
        rhs = apply(matrices[stage], col)
        numer, den = inverse_terms(matrices[stage + 1], rhs)
        full = [truncate_div(p, den, hfree, cap + gap) for p in numer]
        for i, p in enumerate(full):
            for a, v in p.items():
                if weight(a, hfree) > cap:
                    strip[stage, label, i, a] = v
        if not allow_gaps:
            assert not strip
        result[label] = [
            {a: v for a, v in p.items() if weight(a, hfree) <= cap} for p in full
        ]
    return result, strip


def path(data, col, allow_gaps=False):
    layers = [{(): col}]
    constraints = {}
    for stage in range(2):
        layer, strip = project(data, layers[-1], stage, allow_gaps)
        layers.append(layer)
        constraints.update(strip)
    return layers, constraints


def combine(q, cols):
    return column_sum([scale(p, w) for p in col] for w, col in zip(q, cols) if w)


def null_basis(images):
    # Sparse fraction-preserving elimination on the two systems
    # simultaneously. Each image lists *all* offending monomials.
    pivot = {}
    answer = []
    for i, img in enumerate(images):
        v, coeff = dict(img), {i: F(1)}
        while v:
            lead = min(v)
            if lead not in pivot:
                u = 1 / F(v[lead])
                pivot[lead] = scale(v, u), scale(coeff, u)
                break
            p, c = pivot[lead]
            u = -v[lead]
            v, coeff = add(v, scale(p, u)), add(coeff, scale(c, u))
        if not v:
            answer.append(coeff)
    return answer, len(pivot)


def make_data(q, h, W, N, gap, ystride):
    x, y, z = (F(1, q**k) for k in h)
    rho = 1 + x
    P = {O: F(1), (1, 0, 0): (rho**3 - 1) / x}
    A = {(1, 0, 0): F(1), (0, ystride, 0): F(1), (0, 0, 1): F(1)}
    M = {(1, 1, 1): F(1)}
    matrices = [
        tuple(specialize(p, replacements) for p in (A, M, P))
        for replacements in ({}, {2: z}, {1: y, 2: z})
    ]
    assert specialize(P, {0: x}) == {O: rho**3}
    return h, W, N, gap, matrices


def inputs(data):
    h, W, N, _, _ = data
    for i, a, b, c in product((1, 2), range(2), range(4), (0, 2, W - 1, W + 1)):
        if weight((a, b, c), h) <= N * W:
            yield [{(a, b, c): F(1)} if j == i else {} for j in range(3)]


def generalized_binom(k, r):
    ans = F(1)
    for i in range(r):
        ans *= F(k - i, i + 1)
    return ans


def divided(p, point, beta):
    acc = F(0)
    for a, v in p.items():
        term = v
        for k, x, r in zip(a, point, beta):
            term *= generalized_binom(k, r) * x ** (k - r)
        acc += term
    return acc


def standardize(pairs, count):
    # Dense integral combination of every relation. Each pivot
    # relation has a different last column, so the sum is nonzero.
    q = [F(0)] * count
    for j, b in enumerate(pairs):
        scale0 = lcm(*(x.denominator for x in b.values()))
        for i, x in b.items():
            q[i] += (j + 1) * scale0 * x
    assert all(v.denominator == 1 for v in q)
    return list(map(int, q))


def test(q, h, W, N, gap, ystride):
    data = make_data(q, h, W, N, gap, ystride)
    B = data[-1]
    cols = list(inputs(data))
    images = [path(data, col, True)[1] for col in cols]
    basis, rank = null_basis(images)
    assert len(basis) + rank == len(cols)
    combination = standardize(basis, len(cols))
    col = combine(combination, cols)
    assert any(combination[i] and images[i] for i in range(len(cols)))
    assert not add(*(scale(w, v) for w, v in zip(images, combination)))
    layers, strip = path(data, col)
    assert not strip
    summed = [column_sum(layer.values()) for layer in layers]
    assert all(nonzero(a) for a in summed)
    assert any(k < 0 for p in summed[1] for a in p for k in a)
    assert len(layers[1]) >= 2 and len(layers[2]) > len(layers[1])
    residuals = []
    for j in (0, 1):
        err = subtract(apply(B[j], summed[j]), apply(B[j + 1], summed[j + 1]))
        assert nonzero(err)
        residuals.append(least(err, h))
        assert residuals[-1] > N * W + gap
    total = subtract(apply(B[0], col), apply(B[2], summed[-1]))
    assert least(total, h) > N * W + gap
    for labels, vec in layers[2].items():
        bz, by = labels
        for p in vec:
            for a in p:
                assert a[0] * h[0] <= (N - bz - by) * W
                assert (a[1] - 2 - 2 * ystride) * h[1] < (by + 1) * W
                assert (a[2] - 4) * h[2] < (bz + 1) * W
    out = summed[-1]
    point = tuple(F(1, q**i) for i in h)
    x = point[0]
    rho = 1 + x
    lam = (rho**3 - 1) / x

    def root_jet(i, s):
        return generalized_binom(F(i, 3), s) * lam**s * rho ** (i - 3 * s)

    def evaluated(B0, col0, alpha):
        data = apply(B0, col0)
        a, b, c = alpha
        return sum(
            root_jet(i, j) * divided(p, point, (a - j, b, c))
            for j in range(a + 1)
            for i, p in enumerate(data)
        )

    den = lcm(*(F(z0).denominator for p in out for z0 in p.values()))
    den *= q ** ((N + 2) * W + (2 + 2 * ystride) * h[1] + 4 * h[2])
    unit_cols = [[{O: 1} if i == j else {} for j in range(3)] for i in range(3)]
    Hjets = [
        [evaluated(B[-1], col0, (a, 0, 0)) for a in range(4)] for col0 in unit_cols
    ]
    assert Hjets[0][0] == 1 and Hjets[2][0] == Hjets[1][0] ** 2
    checks = 0
    for a, b, c in product(range(4), range(3), range(3)):
        jr = [[divided(p, point, (s, b, c)) for s in range(a + 1)] for p in out]
        assert all((den * j).denominator == 1 for row in jr for j in row)
        lhs = evaluated(B[-1], out, (a, b, c))
        rhs = sum(Hjets[i][j] * jr[i][a - j] for i in range(3) for j in range(a + 1))
        assert lhs == rhs
        checks += 1
    print(
        f"q={q}, h={h}, W={W}, N={N}, gap={gap}, stride={ystride}. "
        f"{len(cols)} columns, rank {rank}, "
        f"{sum(len(b) > 1 for b in basis)} coupled kernel vectors. "
        f"bins {list(map(len, layers))}, residual orders {residuals} > {N * W + gap}, "
        f"mixed jet checks {checks}."
    )


if __name__ == "__main__":
    test(2, (11, 4, 1), 13, 4, 2, 2)
    test(3, (11, 4, 1), 13, 4, 2, 3)
    print("PASS")
