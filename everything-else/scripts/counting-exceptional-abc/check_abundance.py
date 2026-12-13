#!/usr/bin/env python3
"""Check comparisons and finite instances for Counting exceptional abc triples."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, prod


def compare():
    exponent = Fraction(107849108, 10**8)
    lower = sum(exponent ** j / factorial(j) for j in range(28))
    assert lower > Fraction(29402396, 10**7)
    assert 16 * lower > Fraction(685885, 10**5)**2
    upper = lower + 2*exponent**28/factorial(28)
    assert 16 * upper < Fraction(686, 100)**2
    assert 2*(Fraction(685885, 10**5)-6-Fraction(1, 2)) == Fraction(7177, 10000)
    print("Rational comparisons for A and 4 sqrt(A) passed.")


def radical(x):
    answer, d = 1, 2
    while d*d <= x:
        if x % d == 0:
            answer *= d
            while x % d == 0:
                x //= d
        d += 1
    return answer*x


def smooth(primes, cap):
    result = {1: ()}
    for p in primes:
        previous, result = result, {}
        for x, word in previous.items():
            power = 0
            while x <= cap:
                assert x not in result
                result[x] = word+(power,)
                x *= p
                power += 1
    return result


def test(primes, cap, q, r):
    # We use c/b <= 1+1/r, a rational substitute for the log interval.
    # This implies log(c/b) <= 1/r. All cluster operations preserve it.
    assert 2 <= q and q % 2 == 0 and gcd(q, prod(primes)) == 1
    words = smooth(primes, cap)
    values = sorted(words)
    assert all(p > 1 and all(p % i for i in range(2, p)) for p in primes)
    neighbours = defaultdict(list)
    catalogue = set()
    signs = set()
    for c in values:
        for b in values:
            if b >= c:
                break
            if (c-b)*r > b or (c-b) % q or gcd(b, c) > 1:
                continue
            a = c-b
            assert gcd(a, c) == 1 and a % 2 == 0 and b % 2 == 1
            assert radical(a*b*c)*q*r <= c*prod(primes)*radical(q)
            z = tuple(j-i for i, j in zip(words[b], words[c]))
            assert prod(pow(p, k, q) for p, k in zip(primes, z)) % q == 1
            assert prod(p**abs(k) for p, k in zip(primes, z))*Fraction(c, b) == c*c
            assert z not in signs and tuple(-k for k in z) not in signs
            signs.add(z)
            signs.add(tuple(-k for k in z))
            catalogue.add((b, c))
            neighbours[c].append(b)
    assert catalogue and len(signs) == 2*len(catalogue)
    checks = 0

    def inspect(cluster, avoided):
        assert len(set(cluster)) == len(cluster)
        assert all(gcd(x, avoided) == 1 for x in cluster)
        assert len({x % q for x in cluster}) == 1
        assert (max(cluster)-min(cluster))*r <= min(cluster)

    for c, smaller in neighbours.items():
        cluster = smaller + [c]
        inspect(cluster, 1)
        for ii, v in enumerate(cluster):
            first, second = defaultdict(list), defaultdict(list)
            for u in cluster[:ii]:
                g = gcd(u, v)
                assert (u//g, v//g) in catalogue
                support = tuple(p for p, i, j in zip(primes, words[u], words[v]) if i < j)
                difference = tuple(p for p, i, j in zip(primes, words[u], words[v]) if i != j)
                assert prod(support) == radical(v//g)
                first[v//g].append(u//g)
                outside = prod(p**k for p, k in zip(primes, words[v]) if p not in difference)
                assert u % outside == 0
                second[difference].append(u//outside)
                checks += 1
            for key, group in first.items():
                inspect(group, key)
            for diff, group in second.items():
                inspect(group, prod(primes)//prod(diff))
    print("q=%-4d r=%-4d  smooth=%-5d pairs=%-6d heights=%-5d reductions=%d" %
          (q, r, len(words), len(catalogue), len(neighbours), checks))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    compare()
    for parameters in [
        ((3, 5, 7, 11), 30000, 2, 1),
        ((3, 5, 7, 11, 13), 100000, 2, 91),
        ((3, 5, 7, 11, 13), 100000, 128, 1),
        ((5, 7, 11, 13, 17), 100000, 36, 4),
        ((3, 7, 11, 13, 17, 19), 200000, 100, 2),
    ]:
        test(*parameters)
    print("All finite checks passed.")
