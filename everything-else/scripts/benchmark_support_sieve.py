"""Finite controls for the affine-group sieve on primes dividing one row."""

from itertools import product
from math import gcd, isqrt, prod


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def check_affine_group(prime_factors):
    d = prod(prime_factors)
    units = [a for a in range(d) if gcd(a, d) == 1]
    fixed = 0
    all_bad = 0
    mixed = 0
    for a, h in product(units, range(d)):
        local = [any((a * t + h - t) % s == 0 for t in range(s))
                 for s in prime_factors]
        global_fixed = any((a * t + h - t) % d == 0 for t in range(d))
        assert global_fixed == all(local)
        assert (not any(local)) == (a == 1 and gcd(h, d) == 1)
        fixed += global_fixed
        all_bad += not any(local)
        mixed += any(local) and not all(local)
    assert fixed == len(units) ** 2
    assert all_bad == len(units)
    assert mixed == (d * len(units) - fixed - all_bad)
    if len(prime_factors) > 1:
        assert mixed > 0
    return d * len(units)


def passes(b, d, prime):
    a = 13 * pow(29, b % d, prime) % prime
    return pow(a, (prime - 1) // gcd(d, prime - 1), prime) == 1


def divides_row(b, modulus):
    return (169 * pow(29, 2 * b, modulus) + 1) % modulus == 0


def main():
    affine_maps = sum(check_affine_group(factors) for factors in
                      [(3,), (5,), (7,), (3, 5), (3, 7), (5, 7), (3, 5, 7)])
    primes = [p for p in range(3, 801) if is_prime(p)]
    expected = {227: [5, 613], 483: [5], 45283: [5, 61, 269]}
    comparisons = 0
    for b, row_primes in expected.items():
        assert [p for p in primes if divides_row(b, p)] == row_primes
        for factors in [(3,), (5,), (7,), (3, 5), (3, 7), (5, 7)]:
            d = prod(factors)
            for p in primes:
                if gcd(p, 13 * 29 * d) != 1:
                    continue
                actual = passes(b, d, p)
                assert actual == all(passes(b, s, p) for s in factors)
                if p <= 131:
                    a = 13 * pow(29, b % d, p) % p
                    assert actual == any(pow(t, d, p) == a for t in range(1, p))
                    comparisons += 1
                if divides_row(b, p):
                    assert actual
    # The same prime fails two simultaneous tests on row zero.
    assert not passes(227, 3, 31) and not passes(227, 5, 31)
    assert not divides_row(227, 31)
    # A shift of progression index can change a local test.
    assert passes(227, 3, 19) and not passes(483, 3, 19)
    # Individual local tests are necessary conditions for incidence.
    assert passes(227, 15, 17) and not divides_row(227, 17)
    assert divides_row(45283, 61**2) and 61**4 < 29**(3 * 45283)
    print(f"{affine_maps} affine maps and {comparisons} literal root searches verified")
    print(f"Odd prime divisors through 800 at the three exponents: {expected}")


if __name__ == "__main__":
    main()
