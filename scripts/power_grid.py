#!/usr/bin/env python3
"""Exact finite checks for powers on an exponential grid, Note 104.

The checks have no asymptotic or effectivity assumptions. All arithmetic
is integral or rational, including the final test with the radical.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod
from random import Random


def dot(a, b):
    return sum(i*j for i, j in zip(a, b, strict=True))


def add(a, b):
    return tuple(i+j for i, j in zip(a, b, strict=True))


def clean(P):
    return {a: c for a, c in P.items() if c}


def translate(P, shift):
    """Substitute X_i + shift simultaneously."""
    out = defaultdict(int)
    for a, c in P.items():
        for b in product(*(range(i+1) for i in a)):
            out[b] += c*shift**(sum(a)-sum(b))*prod(comb(i, j) for i, j in zip(a, b))
    return clean(out)


def resultant(f, g):
    """First variable eliminated by a Sylvester determinant in ascending order."""
    def rows(P, n):
        for j in range(n):
            yield [(k+j, (x, y), c) for (k, x, y), c in P.items()]

    a, b = max(f)[0], max(g)[0]
    state = {0: {(0, 0): 1}}
    for row in [*rows(f, b), *rows(g, a)]:
        nxt = defaultdict(lambda: defaultdict(int))
        for mask, terms in state.items():
            for col, e, coeff in row:
                if mask & (1 << col):
                    continue
                sign = (-1)**((mask >> col).bit_count())
                dst = nxt[mask | (1 << col)]
                for v, c in terms.items():
                    dst[add(e, v)] += sign*c*coeff
        state = {key: clean(P) for key, P in nxt.items()}
    return state[(1 << (a+b))-1]


def width(P, w):
    s = [dot(a, w) for a in P]
    return max(s)-min(s)


def resultants():
    # Build inputs in translated coordinates then test the order at 1
    # and the width in the unshifted monomial basis independently.
    def instance(f, g, w):
        H = resultant(f, g)
        assert H
        a, b = max(f)[0], max(g)[0]
        u = min(dot(e, w) for e in f)
        v = min(dot(e, w) for e in g)
        cf = min(dot(e[1:], w[1:]) for e in f)
        cg = min(dot(e[1:], w[1:]) for e in g)
        h = min(dot(e, w[1:]) for e in H)
        left = (h-b*cf-a*cg)*w[0]
        right = (u-cf)*(v-cg)
        assert left >= right
        F, G = translate(f, -1), translate(g, -1)
        R = resultant(F, G)
        assert H == translate(R, 1)
        assert width(R, w[1:]) <= b*width(F, w)+a*width(G, w)
        return left == right

    count = equal = 0
    for a, b, c, d in product((1, 2), (1, 2), (0, 1), (0, 1)):
        f = {(a, c, 0): 1, (0, c, a): 1}
        g = {(b, 0, d): 1, (0, 0, b+d): 2}
        assert instance(f, g, (5, 7, 5))
        count += 1
        equal += 1
    rng = Random(39178)
    for _ in range(35):
        w = [rng.randint(1, 21) for _ in range(3)]
        i, j, k, m = [rng.randint(1, 3) for _ in range(4)]
        u, v = rng.randrange(2), rng.randrange(2)
        f = {(i, u, 0): 1, (0, u, j): 1, (0, u+k, 0): 1}
        g = {(m, 0, v): 1, (0, 0, k+v): 2, (0, j, v): 1}
        equal += instance(f, g, w)
        count += 1
    assert 16 <= equal < count
    print("Sylvester resultants", count, "equalities", equal)


def modular_rank(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for j, c in enumerate(v):
            if c == 0:
                continue
            if j not in pivots:
                inv = pow(c, -1, p)
                pivots[j] = [x*inv % p for x in v]
                break
            v[:] = [(a-c*b) % p for a, b in zip(v, pivots[j])]
    return len(pivots)


def int_binom(n, k):
    return comb(n, k) if n >= 0 else (-1)**k*comb(k-1-n, k)


def interpolation():
    def rank(pts, d):
        cols = list(product(*(range(t) for t in d)))
        return modular_rank(([prod(comb(i, j) for i, j in zip(pt, e))
                              for e in cols] for pt in pts), 65537)

    cases = [([7, 11, 101], [9, 8, 4], 300, 2),
             ([31, 73, 239], [12, 8, 4], 951, 7),
             ([7, 13, 51, 127], [8, 7, 5, 4], 280, 2),
             ([2, 31], [10, 5], 180, 3), ([1], [10], 40, 6)]
    ranks = []
    for s, d, U, w in cases:
        pts = [j for j in product(*(range((U+w)//a+1) for a in s))
               if U < dot(j, s) <= U+w]
        assert rank(pts, d) == len(pts) > 0
        ranks.append(len(pts))
    # With coincident weights, a polynomial of degree six on a line
    # has rank at most seven even over the rationals.
    pts = [(j, 10-j) for j in range(11)]
    assert rank(pts, [4, 4]) == 7
    print("binomial matrices, full ranks mod 65537", ranks, "coincident weights 7/11")
    for a, b in [(-9, 0), (6, 21), (9, 14), (1, 7)]:
        def W(j):
            return int_binom(j-a, b-a+1)
        coeffs = [sum((-1)**(l-j)*comb(l, j)*W(j) for j in range(l+1))
                  for l in range(b-a+2)]
        for j in range(-20, 41):
            assert (W(j) == 0) == (a <= j <= b)
            assert W(j) == sum(t*int_binom(j, l) for l, t in enumerate(coeffs))


def rational_binom(x, n):
    t = Q(1)
    for i in range(n):
        t *= (x-i)/(i+1)
    return t


def convolution(P, R, bounds):
    out = defaultdict(Q)
    for a, c in P.items():
        for b, d in R.items():
            e = add(a, b)
            if all(j <= z for j, z in zip(e, bounds)):
                out[e] += c*d
    return clean(out)


def power_series(U, r, bounds):
    """Expand (1+U)^r in the given box."""
    assert all(sum(a) > 0 for a in U)
    term = {(0,)*len(bounds): Q(1)}
    out = defaultdict(Q)
    i = 0
    while term:
        b = rational_binom(r, i)
        assert (r.denominator**(2*i)*b).denominator == 1
        if b == 0:
            break
        for e, v in term.items():
            out[e] += b*v
        i += 1
        term = convolution(U, term, bounds)
    return clean(out)


def euler_controls():
    rng = Random(95412)
    total = checks = 0
    for U in ({(1,): Q(2, 7), (3,): Q(-5, 13)},
              {(1, 1): Q(1, 169), (2, 1): Q(29**2, 169), (1, 2): Q(1, 169*29**2)},
              {(1, 1, 1): Q(1, 169), (1, 2, 1): Q(1, 7), (1, 1, 2): Q(-2, 11)}):
        D = tuple(map(max, zip(*U)))
        p = len(D)
        J = {(0,)*p: Q(3), (1,)*p: Q(-2), (2,)*p: Q(7)}
        C = lcm(*(x.denominator for x in U.values()))
        for k, M in product((2, 3, 4, 6), (2, 4)):
            limits = tuple(M*d+2 for d in D)
            bounds = tuple(j+4 for j in limits)
            G0 = power_series(U, M+Q(1, k), bounds)
            G = convolution(J, G0, bounds)
            inv = power_series(U, Q(-1, k), bounds)
            cols = {a: rng.randint(-7, 7) for a in product(range(M+1), repeat=p)
                    if sum(a) <= M}
            WG = {e: c*sum(v*prod(comb(i, j) for i, j in zip(e, a))
                           for a, v in cols.items()) for e, c in G.items()}
            out = convolution(WG, inv, bounds)
            assert out
            assert all(all(i <= j for i, j in zip(e, limits)) for e in out)
            assert all((c*(C*k*k)**M).denominator == 1 for c in out.values())
            assert any(any(i > j for i, j in zip(e, limits)) for e in WG)
            total += prod(t+1 for t in bounds)
            checks += 1
    print("Euler quotient boxes", checks, "coefficients including zeros", total)


def filter_test():
    # A finite instance combined to one variable. Comparing k-th powers
    # of rational endpoints certifies the strict tail bounds exactly.
    M, h, j = 12, 128, 6
    N = 29**(2*h)
    U = {(1,): Q(1, 169), (2,): Q(1, 169), (3,): Q(1, 169**2)}
    tau = 3*M
    bounds = (tau+14,)
    d = 169**2*N**3
    V = Q((1+169*N)*(1+169*N*N), d)

    def W(v):
        return prod(v-tau-i for i in range(1, 10) if i != j)

    for k in (2, 3, 4, 6):
        G = power_series(U, M+Q(1, k), bounds)
        WG = clean({(e,): W(e)*c for (e,), c in G.items()})
        R = convolution(WG, power_series(U, Q(-1, k), bounds), bounds)
        assert [e for (e,) in sorted(WG) if tau < e <= tau+9] == [tau+j]
        assert max(R)[0] <= tau
        D = lcm(*(v.denominator for v in [*WG.values(), *R.values()]))

        def evaluate(P):
            return sum(int(D*v)*N**(tau-e) for (e,), v in P.items() if e <= tau)

        A, B = evaluate(WG), evaluate(R)
        assert min(A, B) > 0
        lead = D*WG[tau+j,]/N**j
        radius = abs(lead)/N
        lo, hi = A+lead-radius, A+lead+radius
        assert A-1/Q(d) < lo < hi < A+1/Q(d)
        assert hi < A or A < lo
        assert lo**k < V*B**k < hi**k
        # If y^k = V were rationally solvable, d*y would be integral.
        # Yet the interval gives 0 < |B*y-A| < 1/d.
    print("isolated tail between rational endpoints, b = 128 and 256, k = 2, 3, 4, 6")


def examples():
    for n in range(1, 50):
        X = 29**n
        Y = X**4+3*X**3-X**2+3*X+1
        assert Y*Y == X**8+6*X**7+7*X**6+21*X**4+7*X**2+6*X+1
        assert (Y//X**2) % X == X-1

    # Odd four-bit squares in the multiquadratic field generated
    # by the square roots of 3, 5 and 7, through bit 63.
    found = defaultdict(list)
    for a, b, c in combinations(range(1, 64), 3):
        value = 1+2**a+2**b+2**c
        for t in (1, 3, 5, 7, 15, 21, 35, 105):
            if value % t == 0 and isqrt(value//t)**2*t == value:
                found[t].append(value)
    counts = {t: len(v) for t, v in found.items()}
    assert counts == {1: 4, 3: 4, 5: 2, 15: 2, 21: 1, 105: 3}
    print("four-bit square counts by class below 2^64", sorted(counts.items()))

    # Laurent square identities with an extra free variable. Each
    # displayed multiple is sparse with fixed coefficients.
    for q, c, b, r in product((2, 3, 29), (1, 5, 169), range(1, 23), [1, 2, 5, 11]):
        F = 1+c*q**(2*b)
        H = sum(a*q**i for i, a in
                [(0, 1), (r, -2), (2*r, 1), (2*b, c), (2*b+r, -2*c),
                 (2*b+2*r, c)])
        assert H == F*(1-q**r)**2 and F*H == (F*(1-q**r))**2
        assert gcd(F, q) == 1
    F = 1+169*29**6
    assert F == 2*5**4*80420113
    assert F*(F//625) == (F//25)**2 and F//625 % F != 0


def legendre_rank(rows, fixed):
    pivots = {}
    for p in range(37, 20000, 2):
        if any(p % j == 0 for j in range(3, isqrt(p)+1, 2)):
            continue
        vals = [q % p for q in fixed]+[(1+169*pow(29, 2*b, p)) % p for b in rows]
        if 0 in vals:
            continue
        mask = sum((pow(q, (p-1)//2, p) == p-1) << j for j, q in enumerate(vals))
        while mask:
            i = mask.bit_length()-1
            if i not in pivots:
                pivots[i] = mask
                break
            mask ^= pivots[i]
        if len(pivots) == len(vals):
            break
    return len(pivots)


def squareclasses():
    fixed = [2, 5, 13, 29]
    B = 10**80+123
    u, v = isqrt(2*B**2), isqrt(3*B**2)
    cases = [list(range(1, 257)), list(range(227, 227+256*300, 256)),
             [3**j for j in range(100)],
             [B**k+j*B**(k-1) for k in range(1, 9) for j in range(11)]
             + [u, v, u+v, 2*u+v, 3*u-v+7, 2*u-v+9]]
    for rows in cases:
        assert len(set(rows)) == len(rows)
        assert legendre_rank(rows, fixed) == len(rows)+len(fixed)
    # F_1 and F_3 are dependent if their classes are already allowed.
    larger = fixed+[61, 233, 80420113]
    assert 1+169*29**2 == 2*5*61*233
    rows = list(range(1, 50, 2))
    assert legendre_rank(rows, larger) == len(larger)+len(rows)-2
    print("independent rows modulo", fixed, "in four sets", list(map(len, cases)))
    print("enlarged fixed subgroup, rank loss 2")


def assignment():
    # Every pair shares at least 2 and 5. Their product is still
    # needed when both row polynomials divide the same sparse factor.
    def row(b):
        return 1+169*29**(2*b)

    count = 0
    for b, c in combinations(range(1, 25, 2), 2):
        G, H = row(b), row(c)
        assert gcd(G, H) % 10 == 0
        P = 1+169*(29**(2*b)+29**(2*c))+169**2*29**(2*b+2*c)
        assert P == G*H
        assert P // gcd(G, H) < P
        for k in (2, 3, 5):
            for e in range(1, k):
                assert G**e * H**e * P**(k-e) == (G*H)**k
                count += 1
    print("multiple factors with common numerical primes", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    resultants()
    interpolation()
    euler_controls()
    filter_test()
    examples()
    squareclasses()
    assignment()
    print("PASS")
