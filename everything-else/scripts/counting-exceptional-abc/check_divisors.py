#!/usr/bin/env python3
"""Exhaustive finite examples and rational rank checks for prescribed divisors."""
from collections import defaultdict
from fractions import Fraction
from math import gcd, prod
from check_abundance import smooth, radical


def valuation(x, p):
    assert x > 0 and p >= 2
    k = 0
    while x % p == 0:
        k += 1
        x //= p
    return k


def exact_rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for j in sorted(basis):
            if v[j]:
                v = [x-v[j]*y for x, y in zip(v, basis[j])]
        leading = next((i for i, t in enumerate(v) if t), None)
        if leading is not None:
            basis[leading] = [t/v[leading] for t in v]
    return len(basis)


def is_prime(k):
    return k > 1 and all(k % i for i in range(2, k) if i*i <= k)


def finite(primes, cap, moduli):
    base = sorted(smooth(primes, cap))
    prime_cubes, selected_a = [], []
    print("Allowed primes:", primes, "cap:", cap, "smooth integers:", len(base))
    print("m  count  a  b  c  rad(abc)  c/rad(abc)")
    for m in moduli:
        allowed = [p for p in primes if m % p]
        active = prod(allowed)
        q = 2*m
        buckets = defaultdict(list)
        count = 0
        best = (Fraction(0), 0, 0, 0, 0)
        for c in base:
            if gcd(c, q) != 1:
                continue
            bucket = buckets[c % q]
            for b in reversed(bucket):
                if 2*b < c:
                    break
                if gcd(b, c) != 1:
                    continue
                count += 1
                a = c-b
                qrad = radical(q)
                residual = a//q
                arad = qrad*radical(residual)//gcd(qrad, radical(residual))
                P = arad*prod(p for p in allowed if (b*c) % p == 0)
                assert a % q == 0 and P*q <= active*a*qrad
                best = max(best, (Fraction(c, P), a, b, c, P))
            bucket.append(c)
        ratio, a, b, c, P = best
        if not count:
            assert m == 5**2*11*13 and cap == 10**8
            print(m, count, 'no pairs at this cap')
            continue
        assert b+a == c and c <= 2*b and gcd(a, b) == 1
        assert a % (2*m) == 0 and P == radical(a)*radical(b)*radical(c)
        assert P == Fraction(c, 1)/ratio
        print(m, count, a, b, c, P, ratio)
        p = next((p for p in range(2, 100) if p**3 == m and is_prime(p)), None)
        if p is not None and p not in primes:
            prime_cubes.append(p)
            selected_a.append(a)
    if prime_cubes:
        rows = [[valuation(a, p) for p in prime_cubes] for a in selected_a]
        assert all(row[i] >= 3 for i, row in enumerate(rows))
        rank = exact_rank(rows)
        max_cover = max(sum(t > 0 for t in row) for row in rows)
        assert rank*max_cover >= len(prime_cubes)
        print("Moving prime columns:", len(prime_cubes),
              "largest row support:", max_cover, "exact rank:", rank)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    finite((3, 5, 7, 11, 13, 17, 19), 10**12,
           [p**3 for p in range(23, 80) if is_prime(p)])
    finite((3, 5, 7, 11, 13, 17, 19), 10**8, [2**7*3, 3**2*5*7, 5**2*11*13])
