"""Finite field and prime-power checks for the benchmark progression."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt

C = 13 * 29**227
DYADIC_DENSITY = Fraction(10923, 65536)


def check_layers():
    for ell, height in ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1)):
        powers = [ell**r for r in range(1, height + 1)]
        modulus = powers[-1]
        accepted = total = 0
        for scalar, first, second in product(range(modulus), repeat=3):
            if scalar % ell == 0:
                continue
            total += 1
            if all((scalar - 1) % n != 0 or first % n != 0 or second % n == 0 for n in powers):
                accepted += 1
        expected = 1 - sum(Fraction(ell, n**3) for n in powers)
        assert Fraction(accepted, total) == expected
        print(f"ell={ell}, depth={height}: {accepted}/{total} = {expected}")
    assert DYADIC_DENSITY * Fraction(8, 9) == Fraction(3641, 24576)
    cube_cases = [(s, first, second) for s in (1, 2) for first in range(3) for second in range(3)]
    cube_passes = sum(s != 1 or second == 0 for s, _, second in cube_cases)
    assert Fraction(cube_passes, len(cube_cases)) == Fraction(2, 3)
    assert DYADIC_DENSITY * Fraction(2, 3) == Fraction(3641, 32768)
    assert (1 + C**2 * pow(29, 512 * 2, 61)) % 61 == 0 and pow(13, 20, 61) == 47
    print("Cube slice: 12/18 cubic cases, combined density 3641/32768; p=61 hits j=2 only outside the cube slice.")


def smallest_factors(limit):
    factors = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for n in range(p * p, limit + 1, p):
                if factors[n] == n:
                    factors[n] = p
    return factors


def order_mod_prime(base, p, factors):
    order = remainder = p - 1
    while remainder > 1:
        q = factors[remainder]
        while remainder % q == 0:
            remainder //= q
        while order % q == 0 and pow(base, order // q, p) == 1:
            order //= q
    return order


def check_primes(limit):
    factors = smallest_factors(limit)
    eligible = hits = 0
    early_hits = []
    cubic_exclusions = []
    deep = []
    for p in range(3, limit + 1, 2):
        if factors[p] != p or p in (13, 29):
            continue
        eligible += 1
        target = -pow(C, -2, p) % p
        a = pow(29, 512, p)
        order = order_mod_prime(a, p, factors)
        occurs = pow(target, order, p) == 1
        hits += occurs
        if pow(29, p - 1, p * p) == 1:
            deep.append(p)
        if p < 2000:
            orbit = {pow(a, j, p) for j in range(p - 1)}
            assert len(orbit) == order and occurs == (target in orbit)
        if p < 20000:
            root = pow(target, (p - 1) // gcd(512, p - 1), p) == 1
            passed = p % 3 != 1 or pow(29, (p - 1) // 3, p) != 1 or pow(13, (p - 1) // 3, p) == 1
            assert not occurs or (root and passed)
            if occurs:
                early_hits.append(p)
            if root and not passed:
                cubic_exclusions.append(p)
    assert (eligible, hits, deep) == (78495, 10571, [])
    assert (len(early_hits), len(cubic_exclusions), cubic_exclusions[0]) == (298, 45, 157)
    assert (C * C * pow(35, 512, 157) + 1) % 157 == 0
    assert (pow(29, 52, 157), pow(13, 52, 157)) == (1, 144)
    print(f"Through {limit}: {hits} incident among {eligible} eligible primes; h > 1 at {deep}.")
    print(f"Below 20000: {len(early_hits)} incident; {len(cubic_exclusions)} dyadic passes excluded by cubes.")
    print("First cubic exclusion: p=157. Root 35; 52nd powers of 29 and 13 are 1 and 144.")


def valuation_in_progression(base, coefficient, j, p):
    value = 0
    modulus = p
    while (1 + coefficient**2 * pow(base, 454 + 512 * j, modulus)) % modulus == 0:
        value += 1
        modulus *= p
    return value


def check_valuation_cases():
    # 126 has Fermat valuation 3 at 5. All indices hit modulo 5.
    assert 52**24 < 29**681
    for coefficient, t, expected in ((2, 1, {1: 125}), (7, 2, {2: 125}),
                                     (57, 3, {3: 100, 4: 20, 5: 4, 6: 1})):
        assert pow(126, 4, 125) == 1 and pow(126, 4, 625) != 1
        assert pow(coefficient, 4, 5**t) == 1 and pow(coefficient, 4, 5**(t + 1)) != 1
        counts = Counter(min(valuation_in_progression(126, coefficient, j, 5), 6) for j in range(125))
        assert counts == expected
        print(f"Synthetic p=5, h=3, t={t}: valuations capped at 6 give {dict(sorted(counts.items()))}.")


def check_square_hits():
    # Use the entire orbit modulo p² so that both the first hit and the period are exact.
    for p, expected_period, expected_first in ((5, 5, 1), (17, 17, None), (61, 183, 176),
                                               (101, 2525, 712), (157, 2041, None)):
        modulus = p * p
        a = pow(29, 512, modulus)
        target = -pow(C, -2, modulus) % modulus
        value = 1
        period = 0
        first = None
        while True:
            if value == target:
                assert first is None
                first = period
            period += 1
            value = value * a % modulus
            if value == 1:
                break
        assert (period, first) == (expected_period, expected_first)
        first_mod_p = next((j for j in range(p - 1) if pow(a, j, p) == target % p), None)
        if first_mod_p is not None:
            b = 227 + 256 * first_mod_p
            q13 = (pow(13, p - 1, modulus) - 1) // p
            q29 = (pow(29, p - 1, modulus) - 1) // p
            assert ((q13 + b * q29) % p == 0) == (first == first_mod_p)
        if first is not None:
            assert pow(29, 256 * period, modulus) in (1, modulus - 1)
            assert all((1 + C**2 * pow(a, j, modulus)) % modulus == 0 for j in (first, first + period))
        print(f"p={p}: first square hit {first}, period {period}.")


if __name__ == "__main__":
    check_layers()
    check_primes(1_000_000)
    check_valuation_cases()
    check_square_hits()
