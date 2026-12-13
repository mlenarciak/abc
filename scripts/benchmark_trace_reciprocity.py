#!/usr/bin/env python3
"""Replay the two period-nine filters directly from the digit matrices."""
from collections import Counter
from itertools import product
from math import gcd


def word(a, r):
    f = 1 + a * r
    x, y, z, w = 1, 0, 0, 1
    for digit in (a, a * f**3, a * f, a * f**2):
        x, y, z, w = x * digit + y, x, z * digit + w, z
    p = x * x + y * y
    d = x * z + y * w
    k = p - a * d
    theta = (a * f**4 + r) * p + 2 * d
    assert x * w - y * z == 1
    return x, y, p, k, theta


def quartic_exp(x, y, q):
    root = {13: 5, 29: 12}[q]
    assert root * root % q == q - 1
    num, den = (x + root * y) % q, (x - root * y) % q
    assert num and den
    ratio = num * pow(den, -1, q) % q
    power = pow(ratio, (q - 1) // 4, q)
    return (1, root, q - 1, q - root).index(power)


def legendre(z, q):
    value = pow(z, (q - 1) // 2, q)
    assert value in (1, q - 1)
    return 1 if value == 1 else -1


def local(q):
    rows = {}
    for a, r in product(range(q), repeat=2):
        x, y, p, k, theta = word(a, r)
        if theta % q:
            continue
        assert k % q and p % q
        # A nonzero partial derivative makes every base row lift to q
        # solutions of each trace lift. Finite differences at step q
        # give the exact partial derivatives mod q.
        da = (word(a + q, r)[4] - theta) // q % q
        dr = (word(a, r + q)[4] - theta) // q % q
        assert da or dr
        s = a * pow(k, -1, q) % q
        assert s not in rows
        l = (1 + 6 * s**2 + s**4) % q
        b = (1 + 10 * s**2 + 5 * s**4) % q
        assert l and b
        scale = b**2 * pow(l, -3, q) % q
        assert (x % q, y % q) == ((1 + s**2) * scale % q, 2 * s * scale % q)
        assert k % q == b**3 * pow(l, -4, q) % q
        assert p % q == b**4 * pow(l, -5, q) % q
        assert (1 + a * r) % q == (1 - s**2) * l**2 * pow(b, -2, q) % q
        rows[s] = a, r, quartic_exp(x, y, q), legendre(k, q)
    assert set(rows) == set(range(q))
    return rows


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def check_jacobi():
    total = 0
    for a in range(2, 64, 2):
        for r in range(-62, 64, 2):
            x, y, p, k, theta = word(a, r)
            if theta % 16 != 2:
                continue
            f = 1 + a * r
            u = theta // 2
            q = (a * a * f**4 + f + 1) // 2
            assert u > 0 and q > 0
            assert q % 8 == (1 + a) % 8
            assert x % 4 == 1 and y % 4 == 0 and p % 16 == (1 + 4 * a) % 16
            assert k + a * u == p * q
            assert (f * f * a * u + 1) % q == (u * u + 1) % p == 0
            assert gcd(u, p * abs(k) * q) == 1
            assert jacobi(-a, q) == jacobi(p, u) == jacobi(k, u) == jacobi(q, u) == 1
            total += 1
    return total


def main():
    local13, local29 = local(13), local(29)
    accepted = []
    counts = Counter()
    for a4, s13, s29 in product((0, 2), range(13), range(29)):
        a13, r13, psi13, chi13 = local13[s13]
        a29, r29, psi29, chi29 = local29[s29]
        law1 = (psi13 - psi29) % 4 == a4
        law2 = chi13 == chi29
        counts[law1, law2] += 1
        if law1 and law2:
            accepted.append((a4, s13, s29, a13, r13, a29, r29))
    assert sum(counts.values()) == 754
    assert sum(n for (first, _), n in counts.items() if first) == 157
    assert sum(n for (_, second), n in counts.items() if second) == 362
    assert len(accepted) == 73
    assert all(not (a13 == a29 == 0 and a4 == 2)
               and not ((1 + a13*r13) % 13 == 0 and a29*r29 % 29 == 0)
               and not ((1 + a29*r29) % 29 == 0 and a13 == 0)
               for a4, _, _, a13, r13, a29, r29 in accepted)
    assert {(a4, a13, r13) for a4, _, _, a13, r13, a29, r29 in accepted
            if a29 * r29 % 29 == 0} == {(0, 0, 0), (2, 2, 7), (2, 11, 6)}
    assert all((s == 1) == ((t == 1) == (a4 == 0))
               for a4, s, t, *_ in accepted if s in (1, 12) and t in (1, 28))
    for q in (13, 29):
        direction_counts = Counter()
        for x,y in [(n, 1) for n in range(q)] + [(1, 0)]:
            if (x*x+y*y) % q:
                direction_counts[quartic_exp(x, y, q)] += 1
        assert direction_counts == Counter({j: (q-1)//4 for j in range(4)})
    for a4 in (0, 2):
        roots = [(a, r) for a, r in product(range(16), repeat=2)
                 if a % 4 == a4 and word(a, r)[4] % 16 == 2]
        assert len(roots) == 4 and len({a for a,r in roots}) == 4
        assert all(r % 2 == 0 for a, r in roots)
    a, r = 754, 6032
    _, _, _, _, theta = word(a, r)
    assert theta % 16 == 2 and theta % 377 == a % 377 == r % 377 == 0
    assert a % 4 == 2 and (2, 0, 0) not in [row[:3] for row in accepted]
    print("Local distributions of (quartic exponent, Legendre sign)")
    for q, rows in ((13, local13), (29, local29)):
        print(q, sorted(Counter((psi, chi) for _, _, psi, chi in rows.values()).items()))
        print("  s with R = 0", sorted(s for s, (a, r, _, _) in rows.items() if r == 0))
    print("Law I, Law II, both", 157, 362, len(accepted))
    print("Survivors by A mod 4", sorted(Counter(row[0] for row in accepted).items()))
    for name, condition in (
        ("13|A", lambda s, t: s == 0),
        ("29|A", lambda s, t: t == 0),
        ("13|F", lambda s, t: s in (1, 12)),
        ("29|F", lambda s, t: t in (1, 28)),
        ("377|F", lambda s, t: s in (1, 12) and t in (1, 28)),
    ):
        blocks = [(a4, s, t) for a4, s, t, *_ in accepted if condition(s, t)]
        print(name, len(blocks), blocks)
    print("Signed and unsigned exact Jacobi tests", check_jacobi())
    return accepted


if __name__ == "__main__":
    main()
