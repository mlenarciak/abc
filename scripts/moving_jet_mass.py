"""Exact finite tests for the three valuation profiles of Note 98.

The optimization is homogeneous in positive weights. We use rational weights
in place of logarithms, so these checks require no floating-point comparisons.
"""
from collections import Counter
from fractions import Fraction as F
from math import ceil, gcd, prod

stats = Counter()


def val(n, q):
    assert n
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def support(n):
    q = 2
    while q*q <= n:
        if n % q == 0:
            yield q
            n //= q**val(n, q)
        q += 1
    if n > 1:
        yield n


def layers(a, b, D):
    rho = {q: b[q]/a[q] for q in a}
    E = sum(min(a[q]*b[r], a[r]*b[q]) for q in a for r in a)
    assert E >= sum(min(a[q], b[q]) for q in a)**2
    levels = sorted({F(0), *rho.values()})
    rows = [(t, t-s, sum(a[q] for q in a if rho[q] >= t))
            for s, t in zip(levels, levels[1:])]
    assert E == sum(d*A**2 for t, d, A in rows)
    delta = {q: sum((d*A/2 for t, d, A in rows if rho[q] >= t), F(0))
             for q in a}
    assert E == 2*sum(a[q]*delta[q] for q in a)

    def P(x):
        return sum((d*max(F(0), A/2-x) for t, d, A in rows), F(0))

    assert 2*P(0) == sum(b.values())
    for L in (D, 2*D):
        values = [P(F(i, L)) for i in range(L+1)]
        assert values[-1] == 0 and 8*sum(values[1:]) <= L*E
        for q in a:
            assert all(y + rho[q]*F(i, L) >= delta[q] for i, y in enumerate(values))
    stats["layers"] += 1
    stats["strict mass gains"] += E > 0
    return delta, P


def check(U, g, r, s, D):
    assert gcd(r, s) == 1 and (U*U+1) % (g*g) == 0
    m = (U*U+1)//(g*g)
    e = gcd(g, s)
    h, c = g//e, s//e
    a = U*c-h*r
    if not a:
        return
    A = abs(r*r-m*s*s)
    G = gcd(A, m)
    assert G == gcd(r*r, m)
    C = h*h*G
    B = (e*e*m//G, r*r//G, A//G)
    assert all(gcd(x, y) == 1 for i, x in enumerate(B) for y in B[i+1:])
    assert (C*B[0], C*B[1], C*B[2]) == (U*U+1, (a-U*c)**2, abs(a*a-2*U*a*c-c*c))
    assert gcd(c, C) == 1 and U*abs(a)*c <= h*h*A + c*c
    primes = list(support(C))
    for q in primes:
        if val(G, q) % 2:
            assert B[1] % q == 0
    if not primes:
        return
    # Rational weights scaled so the core mass lies in (0,1].
    total = sum(val(C, q)*q.bit_length() for q in primes) + (r+s) % 5
    weights = {q: F(2*q.bit_length(), total) for q in primes}
    mass = {q: weights[q]*val(C, q)/2 for q in primes}
    sigma = sum(mass.values())
    data = [layers(mass, {q: weights[q]*val(x, q) for q in primes}, D) for x in B]
    ds = [row[0] for row in data]
    P, R, T = [row[1] for row in data]
    Q = prod(q**ceil(D*val(C, q)*(sigma+sum(d[q] for d in ds))/2) for q in primes)
    if all(any(v > 0 for v in d.values()) for d in ds):
        stats["all three gains"] += 1
    stats["elements"] += 1
    # z^i y^j H^k lies in the permitted space for the displayed lower
    # bounds because expanding either z or H preserves weight 2i+j+2k.
    # Clearing c^(j+2k) suffices even without the unused powers of c.
    Z = U*U + 1
    Y = a-U*c
    H = a*a-2*U*a*c-c*c
    for i, k in ((0, 0), (1, 0), (0, 1), (2, 1), (1, 2), (D//2, 1)):
        j = max(0, ceil(D*(sigma+max(P(F(i, D)), T(F(k, D)))))-2*i-2*k)
        while 2*(i+k)+j < D*(sigma+R(F(j, 2*D))):
            j += 1
        if j+2*k <= D:
            assert (pow(Z, i, Q)*pow(Y, j, Q)*pow(H, k, Q)) % Q == 0
            stats["divisibilities"] += 1


def plant():
    """Plant simultaneous positive excess at 5, 13 and 17 respectively."""
    g = 5*13*17
    U, N = 0, 1
    for q, residue in ((5, 5), (13, 1), (17, 1)):
        z, power = 0, 1
        for _ in range(4):
            z = next(a for a in range(z, q*power, power)
                     if (a*a+1-g*g*residue) % (q*power) == 0)
            power *= q
        U += N*((z-U)*pow(N, -1, power) % power)
        N *= power
    for D in (7, 17, 29):
        for r in range(13, 13*300, 13):
            if r % 5 and r % 17 == 1 and r % (17**2) != 1:
                check(U, g, r, 1, D)


if __name__ == "__main__":
    for n, g in ((1, 1), (2, 1), (3, 1), (3, 5), (3, 25), (227, 1), (483, 5)):
        for r in range(1, 61):
            for s in range(1, 11):
                if gcd(r, s) == 1:
                    check(13*29**n, g, r, s, 9)
    plant()
    assert stats["all three gains"] > 0
    for k in sorted(stats):
        print(k, stats[k])
