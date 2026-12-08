"""Count Frobenius elements fixing a root and test the polynomial over finite fields."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

C = 13 * 29**227


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def fixes_root(a, h):
    # Substitute t = 2j+1 in (a-1)t = 4h mod 1024.
    return (4*h - a + 1) % gcd(2*(a - 1), 1024) == 0


def check_group():
    by_depth = Counter()
    for a in range(1, 1024, 2):
        residues = {(a - 1)*t % 1024 for t in range(1, 1024, 2)}
        depth = ((a - 1) & -(a - 1)).bit_length() - 1 if a != 1 else 10
        for h in range(256):
            fixed = fixes_root(a, h)
            assert fixed == (4*h in residues)
            # Conjugation by a translation and by generators of the cyclotomic group.
            for conjugate in (h + 1 - a, -h, 5*h):
                assert fixes_root(a, conjugate % 256) == fixed
            if fixed:
                by_depth[depth] += 1
    total, order = sum(by_depth.values()), 512*256
    assert total == 21846 and Fraction(total, order) == Fraction(10923, 65536)
    print("Fixed elements by capped valuation", sorted(by_depth.items()))
    print(f"Density {total}/{order} = {Fraction(total, order)}")


def discrete_log_of_c(p):
    for generator in range(2, p):
        powers = [pow(generator, i, p) for i in range(p - 1)]
        if len(set(powers)) == p - 1:
            return powers.index(C % p)
    raise ArithmeticError(f"No primitive root modulo {p}")


def check_primes():
    primes = [p for p in range(3, 2000, 2) if is_prime(p) and p not in (13, 29)]
    with_root = set()
    for p in primes:
        log_c = discrete_log_of_c(p)
        square = pow(C, 2, p)
        has_root = any((pow(w, 512, p)*square + 1) % p == 0 for w in range(1, p))
        assert fixes_root(p % 1024, log_c % 256) == has_root
        if has_root:
            with_root.add(p)
    assert (len(primes), len(with_root)) == (300, 47)
    print(f"Polynomial has a root at {len(with_root)} of {len(primes)} tested primes")
    for j in (0, 1, 2, 3, 7, 21):
        b = 227 + 256*j
        divisors = [p for p in primes if (169*pow(29, 2*b, p) + 1) % p == 0]
        assert set(divisors) <= with_root
        print(f"b={b}, odd prime divisors below 2000: {divisors}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to verify the assertions")
    check_group()
    check_primes()
