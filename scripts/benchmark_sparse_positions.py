#!/usr/bin/env python3
"""Exact finite controls for Note 52. Run with Python 3.9 or later."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd


@lru_cache(None)
def power29(exponent, modulus):
    return pow(29, exponent, modulus)


@lru_cache(None)
def folded(exponent, b, modulus):
    quotient, remainder = divmod(exponent, 2 * b)
    inverse = -pow(169, -1, modulus)
    return pow(inverse, quotient, modulus) * power29(remainder, modulus) % modulus


def weight(integer):
    count = 0
    while integer:
        integer, digit = divmod(integer, 29)
        count += bool(digit)
    return count


def check_syndromes():
    count = 0
    for b in (3, 8, 24, 227, 483, 739):
        modulus = 1 + 169 * 29 ** (2 * b)
        exponents = (0, 1, b, 2*b-1, 2*b, 2*b+1, b*b+7, 2*b*b-1, 3*b*b+1)
        for exponent in exponents:
            assert power29(exponent, modulus) == folded(exponent, b, modulus)
        for i, j, k in product(exponents, repeat=3):
            common = power29(i, modulus) + 28 * power29(k, modulus)
            signed = common - 2 * power29(j, modulus)
            positive = common + 338 * power29(j + 2*b, modulus)
            reduced = folded(i, b, modulus) - 2 * folded(j, b, modulus)
            reduced += 28 * folded(k, b, modulus)
            assert signed % modulus == reduced % modulus == positive % modulus
            count += 1
        for t in (b, 2*b+1):
            # Two-term nullword from (169*29^(2b))^t = (-1)^t modulo F.
            assert pow(169, t, modulus) * folded(2*b*t, b, modulus) % modulus == (-1)**t % modulus
    assert count == 4374
    print(f"54 folds, {count} signed three-term syndromes, 12 full-row identities")


def check_square_levels():
    # These small square hits test valuations, without the exceptional-size condition.
    for b, p, expected in ((3, 5, (4386, 881, 221)),
                           (8, 5, (10650, 2142, 536)),
                           (24, 17, (36131, 2141, 144))):
        modulus = 1 + 169 * 29 ** (2 * b)
        assert modulus % (p*p) == 0
        counts = Counter()
        for exponent in range(b*b, b*b + 2*b + 1):
            for a, c in product(range(1, 29), repeat=2):
                signed = a * 29**exponent - c
                positive = a * 29**exponent + 169*c * 29**(2*b)
                assert positive - signed == c * modulus
                assert weight(positive) <= 4
                assert signed % modulus == (a * folded(exponent, b, modulus) - c) % modulus
                level = gcd(signed, p*p)
                assert level == gcd(positive, p*p)
                counts[level] += 1
        assert tuple(counts[level] for level in (1, p, p*p)) == expected
        print(f"b={b}, p={p}: {expected} counts at gcd 1, p, p²")



def check_orders():
    # Order folding includes full-row divisors. Use a small full row and both
    # levels of a prime square to keep the independent order search short.
    for b, d in ((1, 142130), (3, 5), (3, 25), (24, 17), (24, 289)):
        assert (1 + 169 * 29**(2*b)) % d == 0
        residue = 29 % d
        order = 1
        while residue != 1:
            residue = residue * 29 % d
            order += 1
        q, t = divmod(order, b)
        assert pow(13, 4*q, d) == pow(29, 4*t, d)
        print(f"b={b}, d={d}: order {order}, folded order identity holds")

def cover(b, n, k):
    """Return positive ordinary digits for the residue n*29^(2bQ)."""
    modulus = 1 + 169 * 29 ** (2 * b)
    block = 29**k
    limit = 7 * 29**(k-1)
    logs = {pow(169, q, block): q for q in range(0, limit, 7)}
    assert len(logs) == 29**(k-1)
    cutoff = 28 * 169**limit
    terms = []
    position = 0
    remainder = n
    while remainder:
        digit = remainder % 29
        if not digit:
            remainder //= 29
            position += 1
        elif remainder > cutoff:
            q = logs[remainder * pow(digit, -1, block) % block]
            terms.append((position, q, digit))
            remainder, residue = divmod(remainder - digit * 169**q, block)
            assert residue == 0 and remainder >= 0
            position += k
        else:
            terms.append((position, 0, digit))
            remainder //= 29
            position += 1
    assert n == sum(c * 29**e * 169**q for e, q, c in terms)

    # Accumulate nonnegative coefficients into ordinary digits using exact carries.
    digits = {}
    for e, q, c in terms:
        pos = e + 2*b*(limit-q)
        if q % 2:
            pos += 2*b
            c *= 169
        while c:
            c, digits[pos] = divmod(digits.get(pos, 0) + c, 29)
            pos += 1
    digits = {e: c for e, c in digits.items() if c}
    assert len(digits) <= 3 * len(terms)
    assert all(1 <= c <= 28 for c in digits.values())
    # Sparse Horner evaluation checks the actual positive word modulo the full row.
    residue = 0
    previous = max(digits)
    for e in sorted(digits, reverse=True):
        residue = (residue * power29(previous-e, modulus) + digits[e]) % modulus
        previous = e
    residue = residue * power29(previous, modulus) % modulus
    assert residue == n * power29(2*b*limit, modulus) % modulus
    return digits, residue


def check_cover():
    assert pow(169, 7, 29**2) == 1 + 12*29
    for b, k in ((8, 1), (24, 1), (227, 2), (483, 2), (739, 2), (3001, 2)):
        modulus = 1 + 169 * 29 ** (2*b)
        target = modulus // 7 + 12345
        limit = 7 * 29**(k-1)
        n = target * pow(29, -2*b*limit, modulus) % modulus
        digits, residue = cover(b, n, k)
        assert residue == target
        print(f"b={b}, k={k}: prescribed residue, {len(digits)} digits, last at {max(digits)}")
    for b, p in ((3, 5), (8, 5), (24, 17)):
        modulus = 1 + 169 * 29 ** (2*b)
        n = p * pow(29, -14*b, modulus) % modulus
        _, residue = cover(b, n, 1)
        assert residue == p and gcd(residue, p*p) == p


if __name__ == "__main__":
    check_syndromes()
    check_square_levels()
    check_orders()
    check_cover()
