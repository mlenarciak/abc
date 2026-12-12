#!/usr/bin/env python3
"""Independent finite checks for the sparse power counting formulas."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod
from random import Random


def digit_count(n, q):
    if q == 2:
        return n.bit_count()
    count = 0
    while n:
        n, r = divmod(n, q)
        count += r != 0
    return count


def lists(q, r):
    D = [a for a in range(1, q) if digit_count(a*a, q) == 1]
    return [t for t in product(D, repeat=r)
            if all(digit_count(2*a*b, q) == 1 for a, b in combinations(t, 2))]


def ordinary_counts(q, bound, r):
    digits = lists(q, r)
    if q == 29:
        assert len(digits) == 3**r+r*3**(r-1)+r*2**(r-1)
    if q == 2:
        assert digits == [(1,)*r]
    d = r*(r+1)//2
    # Compare a direct enumeration with the construction after removing
    # all coincidences of digit positions, without any spacing heuristic.
    threshold = q**bound
    generic = set()
    for pos in combinations(range(bound), r):
        for a in digits:
            locations = []
            for i, j in combinations(range(r), 2):
                v = 2*a[i]*a[j]
                location = pos[i]+pos[j]
                while v % q == 0:
                    v //= q
                    location += 1
                assert v < q
                locations.append(location)
            locations.extend(2*i+int(c*c >= q) for i, c in zip(pos, a))
            if len(set(locations)) < d:
                continue
            root = sum(c*q**i for c, i in zip(a, pos))
            assert 0 < root < threshold
            assert root not in generic
            assert digit_count(root*root, q) == d
            assert (root*root % q != 0) == (pos[0] == 0 and a[0]**2 < q)
            generic.add(root)
    all_count = low_count = gen_count = gen_low = 0
    for y in range(1, threshold):
        if digit_count(y*y, q) != d:
            continue
        all_count += 1
        low_count += y*y % q != 0
        if y in generic:
            gen_count += 1
            gen_low += y*y % q != 0
    assert gen_count == len(generic)
    print("q, B, r, lists, exact/constructed, units-digit exact/constructed",
          q, 2*bound, r, len(digits), (all_count, gen_count), (low_count, gen_low))
    return (all_count, gen_count, low_count, gen_low)


def normal(c, q):
    c = Q(c)
    assert c
    while abs(c) >= q:
        c /= q
    while abs(c) < 1:
        c *= q
    return c


def density(a, q):
    D = lcm(*(x.denominator for x in a))
    d = D
    while gcd(d, q) != 1:
        d //= gcd(d, q)
    ell = 1
    while (q**ell-1) % d:
        ell += 1
    count = sum(sum(int(D*t)*q**u for t, u in zip(a, e)) % d == 0
                for e in product(range(ell), repeat=len(a)))
    return Q(count, ell**len(a))


def floor_root(n, k):
    left, right = 0, n+1
    while left+1 < right:
        mid = (left+right)//2
        if mid**k <= n:
            left = mid
        else:
            right = mid
    return left


def multinomial_terms(a, k):
    d = len(a)
    linear = {tuple(int(i == j) for j in range(d)): x for i, x in enumerate(a)}
    result = power(linear, k)
    assert len(result) == comb(k+d-1, k)
    return result


def signed_lists(c, q, r, k=2):
    assert len(c) == comb(k+r-1, k)
    ref = Counter(normal(x, q) for x in c)
    D = set()
    for x in ref:
        if x < 0 and k % 2 == 0:
            continue
        for u in range(k):
            t = x*q**u
            y = Q(floor_root(abs(t.numerator), k), floor_root(t.denominator, k))
            D.update(a for a in (y, -y) if a**k == t)
    out = {}
    for a in product(sorted(D), repeat=r):
        if a[-1] < 0:
            continue
        coeff = multinomial_terms(a, k).values()
        if Counter(normal(x, q) for x in coeff) == ref:
            out[a] = density(a, q)
    return out


def signed():
    assert signed_lists([1, 1, -1], 2, 2) == {(-1, 1): 1}
    c = [Q(1, 9), Q(1, 9), Q(-1, 9)]
    assert signed_lists(c, 2, 2) == {(Q(-4, 3), Q(4, 3)): Q(1, 2)}
    assert signed_lists([1, 1, 1], 3, 2) == {}
    assert signed_lists([1, 1, 2], 3, 2) == {(1, 1): 1}
    assert signed_lists([1, 1, 1, 1, -1, -1], 2, 3) == {
        (-1, -1, 1): 1, (-1, 1, 1): 1, (1, -1, 1): 1}
    assert signed_lists([Q(1, 9)], 2, 1) == {(Q(4, 3),): 0}
    assert signed_lists([-1, 3, -3, 1], 2, 2, 3) == {(-1, 1): 1}
    assert signed_lists([Q(x, 27) for x in [1, 3, 3, 1]], 2, 2, 3) == {
        (Q(4, 3), Q(4, 3)): Q(1, 2)}
    assert signed_lists([1, 4, 6, 4, 1], 2, 2, 4) == {(1, 1): 1}
    # A finite search in bounded exponent boxes, with leading
    # cancellations and repeated exponents allowed.
    for B in (32, 64, 96):
        powers = [1 << i for i in range(B+6)]
        overall = set()
        for i, j in combinations(range(len(powers)+1), 2):
            z = powers[i]+powers[j-1]
            for t in powers:
                v = z-t
                if 0 < v < 1 << B:
                    u = isqrt(v)
                    if u*u == v:
                        overall.add(u)
        basic = {2**j-2**i for i, j in combinations(range(B//2+1), 2)}
        assert basic <= overall
        corrected = {r//3 for r in overall if r % 3 == 0}
        special = {(2**j-2**i)//3 for i, j in combinations(range(B//2+1), 2)
                   if (j-i) % 2 == 0}
        assert special <= corrected and len(special) == (B//4)**2
        print("signed numerator bits, square counts all/constructed and after division by 9",
              B, (len(overall), len(basic)), (len(corrected), len(special)))


def power(H, k):
    P = {(0,)*len(next(iter(H))): 1}
    for _ in range(k):
        out = defaultdict(int)
        for e, a in P.items():
            for f, b in H.items():
                out[tuple(i+j for i, j in zip(e, f))] += a*b
        P = {e: a for e, a in out.items() if a}
    return P


def support():
    rng = Random(73789)
    trials = cancellations = 0
    for d in range(1, 5):
        simplex = [(0,)*d]+[tuple(int(i == j) for j in range(d)) for i in range(d)]
        for t in range(36):
            points = set(simplex)
            points.update(tuple(rng.randint(-1, 2) for _ in range(d)) for _ in range(t % 5))
            H = {a: rng.choice([-2, -1, 1, 2]) for a in sorted(points)}
            for k in range(2, 6):
                G = power(H, k)
                ref = comb(k+d, k)
                assert len(G) >= ref
                assert (len(G) == ref) == (len(H) == d+1)
                cancellations += sum(map(abs, G.values())) < sum(map(abs, H.values()))**k
                trials += 1
    assert cancellations
    print("full-dimensional polynomial powers and sign cancellations", trials, cancellations)


def higher():
    for k in range(3, 129):
        assert any(digit_count(comb(k, j), 2) != 1 for j in (1, 2))
    for k in range(3, 8):
        odd = [y for y in range(1, 1 << 20, 2) if (y**k).bit_count() <= k+1]
        print("k, odd roots below 2^20 with at most k+1 bits", k, len(odd), odd[:10])
    for q, k, r, b in [(3, 3, 2, 10), (4, 3, 3, 8), (6, 3, 3, 6), (7, 4, 2, 6),
                       (8, 3, 2, 5), (10, 4, 3, 5), (11, 5, 2, 4), (29, 3, 3, 4)]:
        single = [a for a in range(1, q) if digit_count(a**k, q) == 1]
        good = set()
        for a in product(single, repeat=r):
            terms = multinomial_terms(a, k)
            if not all(digit_count(c, q) == 1 for c in terms.values()):
                continue
            for z in combinations(range(b), r):
                shifted = [c*q**sum(i*j for i, j in zip(z, v)) for v, c in terms.items()]
                if len({normal(t, q) / t for t in shifted}) != len(shifted):
                    continue
                y = sum(c*q**i for i, c in zip(z, a))
                assert y**k == sum(shifted) and y not in good
                assert digit_count(y**k, q) == len(terms)
                assert (y**k % q != 0) == (z[0] == 0 and a[0]**k < q)
                good.add(y)
        exact = sum(digit_count(y**k, q) == comb(k+r-1, k) for y in range(1, q**b))
        assert exact >= len(good)
        print("q, k, r, B, powers exact/constructed", q, k, r, b*k, (exact, len(good)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    support()
    signed()
    higher()
    for r in range(1, 8):
        A = lists(29, r)
        assert len(A) == 3**r+r*3**(r-1)+r*2**(r-1)
        assert all(t[0]**2 < 29 for t in A)
    for q, b, r in [(2, 23, 3), (3, 12, 3), (4, 9, 2), (8, 6, 3),
                    (10, 6, 2), (12, 5, 2), (29, 4, 2), (29, 4, 3)]:
        ordinary_counts(q, b, r)
    print("PASS")
