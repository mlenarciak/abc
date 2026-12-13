#!/usr/bin/env python3
"""Check the signed exterior characters and local quartic splitting from the digits."""

from collections import Counter
from math import gcd, isqrt


TARGET_U = 13 * 29**739


def prime_powers(n):
    p = 2
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            yield p, exponent
        p += 1
    if n > 1:
        yield n, 1


def valuation_and_unit(n, prime):
    exponent = 0
    while n % prime == 0:
        n //= prime
        exponent += 1
    return exponent, n


def character(n, prime):
    residue = pow(n % prime, (prime - 1) // 2, prime)
    return -1 if residue == prime - 1 else residue


def word(a, r):
    f = 1 + a * r
    t = (a * f**4 + r) // 2
    x, y, z, d = 1, 0, 0, 1
    for digit in (a, a * f**3, a * f, a * f**2):
        x, y, z, d = x * digit + y, x, z * digit + d, z
    assert x * d - y * z == 1
    p = x * x + y * y
    u = t * p + x * z + y * d
    m = t * t + f**4
    assert u * u + 1 == m * p * p and isqrt(m)**2 != m
    pi_squared = quadratic_product((x, -y), (x, -y), -1)
    assert quadratic_product((t, f*f), pi_squared, -1) == (u, 1)
    return f, t, m, p, u


def quadratic_product(left, right, m):
    a, b = left
    c, d = right
    return a * c + m * b * d, a * d + b * c


def gaussian_power(value, exponent, prime):
    def multiply(left, right):
        a, b = quadratic_product(left, right, -1)
        return a % prime, b % prime

    result = (1, 0)
    while exponent:
        if exponent % 2:
            result = multiply(result, value)
        value = multiply(value, value)
        exponent //= 2
    return result


def cayley(x, prime):
    inverse_norm = pow((x*x+1) % prime, -1, prime)
    return (x*x-1) * inverse_norm % prime, 2*x * inverse_norm % prime


def quartic_character(u, prime):
    order = prime - character(-1, prime)
    return gaussian_power(cayley(u, prime), order // 4, prime)


def check_cayley_map():
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
    count = 0
    for prime in primes:
        for u in range(prime):
            if (u*u+1) % prime == 0:
                continue
            tau = cayley(u, prime)
            phase = quartic_character(u, prime)
            square = gaussian_power(phase, 2, prime)
            assert square == (character(1+u*u, prime) % prime, 0)
            roots = [r for r in range(prime) if (r*r-2*u*r-1) % prime == 0]
            for r in roots:
                assert gaussian_power(cayley(r, prime), 2, prime) == tau
                assert phase == (character(1+r*r, prime) % prime, 0)
            quartic_roots = [x for x in range(prime)
                             if (x**4-4*u*x**3-6*x*x+4*u*x+1) % prime == 0]
            assert len(quartic_roots) == (4 if phase == (1, 0) else 0)
            for x in quartic_roots:
                r = (x*x-1) * pow(2*x, -1, prime) % prime
                assert r in roots and gaussian_power(cayley(x, prime), 2, prime) == cayley(r, prime)
            count += 1
    assert quartic_character(0, 3) == (2, 0)
    assert quartic_character(TARGET_U, 7) == (6, 0)
    assert quartic_character(TARGET_U, 31) == (1, 0)
    return count


def hensel_square_root(value, root, prime, modulus):
    difference = value - root * root
    assert difference % modulus == 0 and root % prime != 0
    lift = (difference // modulus) * pow(2 * root, -1, prime) % prime
    result = root + modulus * lift
    assert (result * result - value) % (prime * modulus) == 0
    return result


def verify_local_data(a, r, counts):
    f, t, m, p, u = word(a, r)
    n = u * u + 1
    gamma_bar = (1 + a * t, -a)
    square = quadratic_product(gamma_bar, gamma_bar, m)
    fourth = quadratic_product(square, square, m)
    assert quadratic_product((u, p), fourth, m) == (t, 1)
    for q, e in prime_powers(abs(f)):
        modulus = q**(4 * e)
        assert q > 2 and gcd(m, q) == 1
        exponent, unit = valuation_and_unit(p, q)
        counts['prime powers'] += 1
        if exponent:
            counts['common primes'] += 1
            counts['twist', exponent % 2, character(unit, q)] += 1
        if r * r % q == 1:
            counts['coincident radicands'] += 1
        if exponent == 0:
            assert quartic_character(u, q) == (character(p, q) % q, 0)
        for base_root, radical_root in ((t, r), (-t, 1)):
            root_m = hensel_square_root(m, base_root, q, modulus)
            radicand = 2 * root_m * (u + p * root_m)
            assert (radicand - radical_root**2) % modulus == 0
            root_l = hensel_square_root(radicand, radical_root, q, modulus)
            assert (root_l**4 - 4*m*p*root_l**2 + 4*m) % (q*modulus) == 0
            fixed_radicand = 2 * p * root_m * (u + p * root_m)
            fixed_exponent, fixed_unit = valuation_and_unit(fixed_radicand, q)
            assert fixed_exponent == exponent and character(fixed_unit, q) == character(unit, q)
            if exponent == 0:
                root_t = (u + p * root_m) % q
                assert (root_t**2 - 2*u*root_t - 1) % q == 0
                assert character(1 + root_t**2, q) == character(p, q)
        assert (r**2 * p - r**2 - 1) % modulus == 0
    if u % 2 and all(valuation_and_unit(n, q)[0] == 1 for q in (5, 61)):
        e, rest = valuation_and_unit(abs(f), 13)
        j, exterior = valuation_and_unit(rest, 29)
        assert character(exterior, 5) == (-1)**e
        assert character(exterior, 61) == (-1)**j
        assert (1 if exterior % 8 in (1, 7) else -1) == (-1)**(e+j)
        counts['genus words'] += 1


def verify_benchmark_characters():
    n = TARGET_U * TARGET_U + 1
    assert all(valuation_and_unit(n, q)[0] == 1 for q in (5, 61))
    assert [(character(13, q), character(29, q)) for q in (5, 61)] == [(-1, 1), (1, -1)]
    assert character(n, 31) == 1 and character(610, 31) == -1
    minima = {}
    for w in range(1, 390, 2):
        if gcd(w, 5*13*29*61) != 1 or character(w, 61) != -1:
            continue
        factors = list(prime_powers(w))
        if any(e > 1 or character(n, q) != 1 for q, e in factors):
            continue
        parity = int(character(w, 5) == -1)
        sign = 1 if w % 4 == 1 else -1
        if w % 8 == sign * 5**(parity+1) % 8:
            minima.setdefault((sign, parity), w)
    assert minima == {(1, 0): 389, (1, 1): 17, (-1, 0): 11, (-1, 1): 7}
    return minima


def main():
    minima = verify_benchmark_characters()
    cayley_tests = check_cayley_map()
    counts = Counter()
    for a in range(2, 102, 2):
        for r in range(-100, 102, 2):
            if r:
                verify_local_data(a, r, counts)
                counts['words'] += 1
    f, t, m, p, u = word(2, 2)
    assert (f, t, m) == (5, 626, 392501) and p % 5 == 0
    assert m % 7 == 4 and 4 * (u + 2*p) % 7 == 5 and character(5, 7) == -1
    for parity in (0, 1):
        for symbol in (-1, 1):
            assert counts['twist', parity, symbol] > 0
    assert counts['coincident radicands'] > 0 and counts['genus words'] > 0
    print(f"{counts['words']} signed words, {counts['prime powers']} prime-power orientations, "
          f"{counts['common primes']} common primes of F and P.")
    print(f"{counts['coincident radicands']} coincident radicands modulo q, "
          f"{counts['genus words']} signed genus controls. Annulus minima {minima}.")
    print(f"{cayley_tests} finite-field parameters checked against every simplest-quartic root.")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run this verifier with Python assertions enabled.')
    main()
