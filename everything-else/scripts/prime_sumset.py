"""Exact controls for paired rows at a fixed index. No packages required."""

from fractions import Fraction
from itertools import product
from math import comb, isqrt
from random import Random


def centers(a, q, length):
    return {q * i for i in range(length)} | {a + q * i for i in range(2 * length - 1)}


def sumset(S, T):
    return {s + t for s in S for t in T}


def weights(T):
    w = {}
    for u, t in product(T, T):
        w[t - u] = w.get(t - u, 0) + 1
    assert sum(w.values()) == len(T) ** 2
    return w


def progressions():
    num = 0
    for a, q, length in product(range(1, 16), range(1, 13), range(1, 13)):
        T = centers(a, q, length)
        Y = a + q * (length - 1)
        w = weights(T)
        assert len(T) <= 3 * length and max(T) <= 2 * Y
        assert len(sumset(T, sumset(T, T))) <= 24 * length
        for j in range(length):
            m = a + q * j
            assert 3 * w[m] >= len(T)
            num += 1
    return num


def shifts(T):
    w = weights(T)
    J = len(sumset(T, sumset(T, T)))
    counts = 0
    for s, h, additive in product((1, -1), (1, 2, 19, 57), (0, 1)):
        C = {(t, additive * (h * t - s * i)) for i in range(2) for t in T}
        sums = {(0, 0)}
        for b in range(1, 4):
            sums = {(a + v, x + y) for a, x in sums for v, y in C}
            assert len(sums) <= (b + 1) * J
        for g, count in w.items():
            p = h * g + s
            if g <= 0 or p <= 2 or p % 2 == 0:
                continue
            targets = set()
            sources = set()
            for t in T:
                if t + g not in T:
                    continue
                source = (t, additive * (h * t - s))
                target = (t + g, additive * h * (t + g))
                assert source in C and target in C
                assert source[0] < target[0]
                assert target[0] - source[0] == g
                assert target[1] - source[1] == additive * p
                sources.add(source)
                targets.add(target)
            assert len(sources) == len(targets) == count
            assert 2 * len(T) * len(targets) >= count * len(C)
            counts += count
    return counts


def rank(columns, n):
    p = 1000000007
    pivots = {}
    for v in columns:
        v = [x % p for x in v]
        for j in range(n):
            if v[j] == 0:
                continue
            if j in pivots:
                h = v[j]
                v[j:] = [(a - h * b) % p for a, b in zip(v[j:], pivots[j])]
                continue
            inv = pow(v[j], -1, p)
            pivots[j] = [a * inv % p for a in v[j:]]
            break
        if len(pivots) == n:
            break
    return len(pivots)


def signed_grid(T, s, h, e, D, A):
    # Two toric generators and an optional additive coordinate.
    C = {(t, e * (h * t - s * i)) for i in range(2) for t in T}
    rows = [
        (u, t, r, i, l)
        for u, t in sorted(C)
        for r in range(1 + e * (D - 1))
        for i, l in product(range(D), repeat=2)
        if r + A * i + l < D
    ]
    prime = 1000000007

    def columns():
        for c, b, j in product(
            range(len(rows) + 1), range(D), range(1 + e * (2 * D - 1))
        ):
            yield [
                (
                    comb(j, r)
                    * t ** (j - r)
                    * comb(c, i)
                    * comb(b, l)
                    * pow(5, c * u, prime)
                    * pow(3, b * u, prime)
                    if j >= r
                    else 0
                )
                for u, t, r, i, l in rows
            ]

    assert rank(columns(), len(rows)) == len(rows)
    return len(rows)


def primes(bound):
    return [
        p for p in range(3, bound + 1, 2) if all(p % q for q in range(2, isqrt(p) + 1))
    ]


def quadratic():
    # gamma=(3+4i)/5, eta=(5+12i)/13, both of norm one.
    # Work in (Z/pZ)[i], including the split product algebra.
    hits = split = lifted = 0
    for p in primes(257):
        if p in (5, 13):
            continue
        s = 1 if p % 4 == 1 else -1
        g, x, y = 0, 1, 0
        while True:
            x, y = (
                (3 * x - 4 * y) * pow(5, -1, p) % p,
                (4 * x + 3 * y) * pow(5, -1, p) % p,
            )
            g += 1
            if (x, y) == (1, 0):
                break
            assert g < p - s
        assert (p - s) % g == 0
        h = (p - s) // g
        a, b, d = 5, 12, 13
        for n in range(1, 201):
            a, b, d = 3 * a - 4 * b, 4 * a + 3 * b, 5 * d
            assert a * a + b * b == d * d
            if (a - d) % p or b % p:
                continue
            hits += 1
            split += s == 1
            lifted += (a - d) % (p * p) == b % (p * p) == 0
            assert h * n - (h * (n - g) - s) == p
    assert 0 < split < hits and lifted > 0
    return hits, split, lifted


def local_pairs():
    rng = Random(377)
    tested = high = 0
    for p in primes(113):
        if p in (13, 29):
            continue
        order = next(g for g in range(1, p) if pow(841, g, p) == 1)
        for n in range(1, 151):
            Z = -169 * 841**n
            if (Z - 1) % p:
                continue
            A = 2 if (Z - 1) % (p * p) == 0 else 1
            high += A == 2
            D = 7
            m = p**D
            for g in range(order, p, order):
                if (p - 1) % g:
                    continue
                h = (p - 1) // g
                for d in range(1, g + 1):
                    if g % d:
                        continue
                    step = g // d
                    v1, v2 = pow(Z, step, m) - 1, pow(841, g, m) - 1
                    assert v1 % (p**A) == v2 % p == 0
                    t = rng.randrange(0, 2 * step)
                    start, end = h * d * (t - step) - 1, h * d * t
                    assert end - start == p
                    for _ in range(5):
                        mu, k = rng.randrange(2), rng.randrange(2)
                        theta = rng.randrange(3)
                        gap = D - A * mu - k - theta
                        a, b, j = (
                            rng.randrange(mu, 9),
                            rng.randrange(k, 9),
                            rng.randrange(theta, 13),
                        )
                        z = pow(Z, a, m) * pow(841, d * b, m) % m
                        factor = comb(a, mu) * comb(b, k)
                        target = (
                            factor
                            * comb(j, theta)
                            * pow(end, j - theta, m)
                            * pow(z, t, m)
                        )
                        partial = 0
                        for r, i, l in product(
                            range(min(gap, j - theta + 1)), range(a + 1), range(b + 1)
                        ):
                            if r + A * i + l >= gap:
                                continue
                            source = (
                                factor
                                * comb(j, theta + r)
                                * pow(start, j - theta - r, m)
                                * pow(z, t - step, m)
                            )
                            partial += (
                                comb(theta + r, r)
                                * p**r
                                * comb(a, i)
                                * comb(b, l)
                                * v1**i
                                * v2**l
                                * source
                            )
                        assert (target - partial) % (p**gap) == 0
                        tested += 1
    assert high > 0
    return tested, high


def exponent_checks():
    n = 0
    for i, j in product(range(1, 60), range(1, 30)):
        eta = Fraction(i, 1000)
        eps = Fraction(j, 100)
        t = 3 * Fraction(1, 5) + eta
        b = 3 * Fraction(1, 5) - 4 * eta - eps
        assert t < 1 and b > 0
        assert (4 * t + b) / 3 == 1 - eps / 3
        assert t - 5 * eta - eps == b
        assert (5 * t - 2 * (5 * eta / 2 + eps)) / 3 == 1 - 2 * eps / 3
        n += 1
    return n


if __name__ == "__main__":
    print("PASS", progressions(), "AP incidences")
    rng = Random(31)
    sets = [set(rng.sample(range(-24, 25), 9)) for _ in range(50)]
    print("PASS", sum(shifts(T) for T in sets), "signed row shifts")
    dims = [
        signed_grid(T, s, h, e, 2, a)
        for T, s, h, e, a in product(
            [{-8, -2, -1, 0, 1}, {-2, 0, 2, 4}], (-1, 1), (1, 7), (0, 1), (1, 2)
        )
    ]
    print("PASS", len(dims), "full ranks (row counts", min(dims), "to", max(dims), ")")
    print("PASS", exponent_checks(), "rational exponent comparisons")
    hits, split, high = quadratic()
    print(
        "PASS",
        hits,
        "quadratic hits including",
        split,
        "split,",
        high,
        "at depth two or more",
    )
    count, high = local_pairs()
    print(
        "PASS",
        count,
        "finite local expansions from hits including",
        high,
        "at depth two or more",
    )
