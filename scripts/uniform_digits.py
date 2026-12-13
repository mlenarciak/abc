#!/usr/bin/env python3
"""Exact finite checks for the uniform digit bound and its zero estimate."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
from random import Random


def binom(n, k):
    return comb(n, k) if n >= 0 else (-1)**k*comb(k-1-n, k)


def independent_columns(cols, p, bound):
    """Stop when bound pivot columns have been found, or return the rank list."""
    pivots = {}
    use = []
    for i, col in enumerate(cols):
        v = [x % p for x in col]
        for j, a in enumerate(v):
            if a == 0:
                continue
            if j not in pivots:
                inv = pow(a, -1, p)
                pivots[j] = [x*inv % p for x in v]
                use.append(i)
                break
            v[:] = [(x-a*y) % p for x, y in zip(v, pivots[j])]
        if len(use) == bound:
            break
    return use


def determinant(cols):
    """Bareiss elimination on a transpose, with exact division checks."""
    M = [list(c) for c in cols]
    sign = d = 1
    n = len(M)
    for i in range(n-1):
        j = next((j for j in range(i, n) if M[j][i]), None)
        if j is None:
            return 0
        if j != i:
            M[i], M[j] = M[j], M[i]
            sign *= -1
        for row in M[i+1:]:
            for k in range(i+1, n):
                row[k], rem = divmod(row[k]*M[i][i]-row[i]*M[i][k], d)
                assert rem == 0
        d = M[i][i]
    return sign*M[-1][-1]


def simplex(s, V):
    yield from (v for v in product(*(range((V+a-1)//a) for a in s))
                if sum(t*i for t, i in zip(s, v)) < V)


def points(s, V):
    # Dynamic programming also counts the empty tuple for h=0.
    z = [1]+[0]*(V-1)
    for a in s:
        for i in range(a, V):
            z[i] += z[i-a]
    return sum(z)


def count_controls():
    rng = Random(48402)
    for _ in range(500):
        s = [rng.randint(1, 120) for _ in range(rng.randrange(14))]
        V = rng.randint(2, 600)
        n = len(s)
        scaled = points(s, V)*factorial(n)*prod(s)
        assert V**n <= scaled <= (V+sum(s))**n
        if n <= 3 and V <= 80:
            assert points(s, V) == len(list(simplex(s, V)))
    print("weighted simplex volume bounds", 500)


def centered(res, m):
    if res < 0:
        return -centered(-res, m)
    s = res % m
    return s if 2*s <= m else s-m


def dense_projection(w, R, f, k, M, trial):
    """Test both counts on a congruence-restricted, half-dense signed box."""
    h, r = len(w)-2, len(R)
    forward = f is None
    lbox = [range(-2, 3) if j == 0 else range(-1, 2) for j in range(h+1)]
    params = list(product(range(-1, 2), *lbox))
    assert 3*M < k
    # Deliberately drop all choices with large positive v before thinning
    # the zero slice. This avoids an assumption of coordinate independence.
    keep = [row for i, row in enumerate(params) if row[0] < 0 or
            (row[0] == 0 and (i+trial) % 2 == trial % 2)]
    if 2*len(keep) < len(params):
        keep.append(next(t for t in params if t[0] == 0 and t not in keep))
    assert 2*len(keep) >= len(params)
    projections = set()
    paired = set()
    check = set()
    for v, *l in keep:
        a = M*v+centered(-k*l[0], M)
        x, rem = divmod(a+k*l[0], M)
        assert not rem
        assert centered(k*l[0], M) == -centered(-k*l[0], M)
        y = [t-u for t, u in zip(l[1:], l)]
        proj = tuple(sum(c*t for c, t in zip(row, [x, *y])) for row in zip(*w[:-1]))
        projections.add(proj)
        # A multiplicative character with possible collisions.
        z_exp = a+sum((j-2)*t for j, t in enumerate(l))
        paired.add((proj, z_exp))
        if forward:
            omitted = tuple(t for j, t in enumerate(l) if j+1 not in R)
            key = (proj, omitted, z_exp)
        else:
            omitted = tuple(t-l[f] if j < f else t for j, t in enumerate(l) if j not in R)
            key = (proj, omitted)
        assert key not in check
        check.add(key)
    if forward:
        count = prod(len(lbox[j-1]) for j in R)
        assert 2*len(projections) >= count and 2*len(paired) >= 3*count
    else:
        count = prod(len(lbox[j]) for j in R)
        assert 2**(h+2-r)*len(projections) >= 3*count
    return len(keep)


def gaps():
    checks = 0
    for a in range(2, 32):
        # Integer substitute for Lambda, chosen separately for this test.
        L = 8*(a+2).bit_length()
        penalty = [Q(0)]
        for d in range(1, a+1):
            penalty.append(penalty[-1]+Q(1, 8*a)+Q(1, d*L))
            for u in range(d):
                assert penalty[d]-penalty[u]-Q(1, 16*a) >= Q(d-u, d*L)
                checks += 1
        assert penalty[-1] <= Q(3, 8)
    print("incidence gap comparisons", checks)


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def projections():
    rng = Random(52307)
    cnt = [0]*4
    dense = 0
    k = 17
    for h in range(7):
        for trial in range(160):
            r = rng.randint(1, h+1)
            w = [tuple(rng.randint(-3, 3) for _ in range(r)) for _ in range(h+1)]
            zero = (0,)*r
            if trial % 3 == 0:
                w[0] = zero
            w.append(zero)
            forward = w[0] == zero
            order = list(range(1, h+1) if forward else range(h, -1, -1))
            # Each minor is smaller than the modulus by Hadamard.
            assert (9*r)**r < 1000000007**2
            idx = independent_columns([w[i] for i in order], 1000000007, r)
            if len(idx) < r:
                continue
            R = [order[i] for i in idx]
            assert determinant([w[i] for i in R])
            if forward:
                cnt[0] += 1
                selected = [sub(w[i-1], w[i]) for i in R]
                assert determinant(selected)
            else:
                f = min(j for j in R if determinant([w[i] if i != j else w[0] for i in R]))
                cnt[1 if f == 0 else 2 if f == h else 3] += 1
                rest = [sub(w[i], w[i+1]) for i in R if i != f]
                assert determinant([w[0], *rest])
                # The common-shift vector reduces to k*w[0] modulo rest.
                assert determinant([w[f+1], *rest]) == 0
                selected = [w[0], sub([k*x for x in w[0]], w[f+1]), *rest]
            if h <= 3:
                dense += dense_projection(w, R, None if forward else f, k,
                                          [2, 3, 4][trial % 3], trial)
            if r <= 4:
                images = {tuple(sum(a*b for a, b in zip(row, choices))
                                for row in zip(*selected))
                          for choices in product(range(3), repeat=len(selected))}
                assert len(images) == 3**len(selected)
    print("points in restricted dense projections", dense)
    assert min(cnt) > 0
    print("projected injections, forward and reverse first/last/interior", cnt)


def residue(x, mod):
    return x.numerator*pow(x.denominator, -1, mod) % mod


def sample(p, Y, k, b, s, U, V, T, side, dependent=False, J=0):
    """Produce a genuine nonzero minor of the difference-coordinate grid."""
    assert len(side) == len(s)+2 and side[0] < k
    e, mod = 2*(p-1), p**b
    gammas = [Q(1)+Q((-1)**i*p**w, p+1) for i, w in enumerate(s)]
    if dependent:
        gammas = [Q(1) for _ in s]
    total = prod(gammas, start=Q(1))
    beta = Q(pow(Y, k, mod)*pow(residue(total, mod), -1, mod) % mod)
    assert beta % p and residue(beta*total, mod) == pow(Y, k, mod)
    factors = [beta, *gammas]
    R = p**J
    weights = list(simplex(s, V))
    rows = list(product(range(U), weights, range(T)))
    N = len(rows)
    assert N == U*T*points(s, V)
    alpha = pow(Y, e*R, mod)
    assert b > J and (alpha-1) % (p*R) == 0
    cumulative = [pow(residue(prod(gammas[i:]), mod), e, mod) for i in range(len(s))]

    def columns():
        for a, *l in product(*(range(-d//2, -d//2+d) for d in side)):
            x, rem = divmod(a+k*l[0], R)
            if rem:
                continue
            y = [t-u for t, u in zip(l[1:], l)]
            z = (Q(Y)**a*prod(g**i for g, i in zip(factors, l)))**e
            approx = pow(alpha, x, mod)*prod(pow(g, w, mod) for g, w in zip(cumulative, y))
            assert residue(z, mod) == approx % mod
            clear = z.denominator**T
            assert clear % p
            col = []
            for u, v, j in rows:
                entry = clear*binom(x, u)*prod(binom(t, r) for t, r in zip(y, v))*z**j
                assert entry.denominator == 1
                col.append(entry.numerator)
            yield col

    data = list(columns())
    idx = independent_columns(data, 1000000007, N)
    assert len(idx) == N, (p, k, s, len(idx), N)
    D = abs(determinant([data[i] for i in idx]))
    assert D
    value = 0
    while D % p == 0:
        value += 1
        D //= p
    # In these samples the congruence is to b and the individual
    # Mahler valuations are at least s_i (no half lost). At precision
    # m, surviving indices satisfy r0 < U+floor((m-1)/(1+J)) and s.r < V+m-1.
    lower = max(m*max(0, N-(U+(m-1)//(1+J))*points(s, V+m-1)) for m in range(1, b+1))
    assert value >= lower > 0
    print("p, k, J, h, columns, minor size, valuation, bound, dependent",
          p, k, J, len(s), len(data), N, value, lower, dependent)


def determinants():
    sample(3, 5, 11, 7, [], 5, 1, 4, [5, 6])
    sample(2, 3, 7, 11, [3], 5, 7, 3, [5, 6, 5])
    sample(3, 5, 9, 7, [2], 5, 5, 3, [5, 6, 5])
    sample(2, 3, 11, 8, [2, 5], 4, 6, 3, [5, 5, 4, 3])
    sample(3, 1+3**6, 7, 6, [2, 5], 4, 6, 3, [5, 5, 4, 3], True)
    sample(2, 3, 9, 8, [1, 3, 5], 3, 6, 2, [4, 5, 4, 3, 3])
    sample(2, 5, 23, 12, [], 5, 1, 4, [17, 7], J=2)
    sample(3, 5, 19, 10, [2], 4, 5, 3, [14, 6, 5], J=1)
    sample(2, 3, 18, 12, [3, 7], 3, 9, 3, [16, 5, 4, 3], J=2)
    sample(3, 5, 29, 11, [2, 5], 4, 6, 3, [23, 6, 5, 4], J=2)
    sample(3, 5, 27, 8, [2, 5], 3, 6, 3, [22, 6, 5, 4], J=2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    count_controls()
    gaps()
    projections()
    determinants()
    print("PASS")
