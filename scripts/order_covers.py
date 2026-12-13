"""Finite arithmetic checks for orders-and-progressions.tex, using only the standard library."""

from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm
from random import Random


def primes(y):
    return [p for p in range(2, y + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def valuation(z, p):
    assert z
    k = 0
    while z % p == 0:
        k += 1
        z //= p
    return k


def check_order(a, k, q, test):
    assert pow(a, k, q) == 1
    for p in test:
        if k % p == 0:
            assert pow(a, k // p, q) != 1
    rem = k
    for p in test:
        while rem % p == 0:
            rem //= p
    assert rem == 1


def lifted_order(a, p, k, test):
    assert gcd(p, a) == 1
    g, m = p - 1, p**k
    for q in test:
        while g % q == 0 and pow(a, g // q, p) == 1:
            g //= q
    v = valuation(a**g - 1, p)
    if p == 2:
        assert a % 4 == 1
    lifted = g * p ** max(k - v, 0)
    check_order(a, lifted, m, test)
    return lifted


def prefixes(a, b, n, data, test):
    Q, G, last = 1, 1, None
    for e, p, d, k, g in sorted(data, reverse=True):
        assert k <= 2 * d * e and (last is None or e <= last)
        last = e
        Q *= p**d
        G = lcm(G, g)
        check_order(a, G, Q, test)
        assert Q > G
        assert (pow(a, n, Q**e) * b - 1) % (Q**e) == 0
        assert b % Q == pow(a, -n, Q)
    return len(data)


def benchmark():
    test = primes(197)
    total = lifted = 0
    rng = Random(29)
    for n in range(1, 701):
        a, b = 841, -169
        val = a**n * b - 1
        data = [(p, valuation(val, p)) for p in test if val % p == 0]
        for mode in range(3):
            sample = []
            for p, k in data:
                if mode == 0:
                    d = 1
                elif mode == 1:
                    d = k
                else:
                    k = rng.randint(1, k)
                    d = rng.randint(1, k)
                g = lifted_order(a, p, d, test)
                lifted += int(d > 1)
                sample.append((k // d, p, d, k, g))
            total += prefixes(a, b, n, sample, test)
    return total, lifted


def partial_summation():
    rng = Random(19)
    checked = 0
    for _ in range(240):
        for s in (1, 2):
            x, g = 0, 0
            lhs = rhs = Fraction(0)
            for _ in range(25):
                y = x + rng.randint(1, 80)
                h = g + rng.randint(0, 40)
                lhs += Fraction(h * (y - x), y ** (s + 1))
                rhs += Fraction(2 * (h - g), y**s)
                assert lhs + Fraction(h, y**s) <= rhs
                x, g = y, h
                checked += 1
    return checked


def short_returns():
    checked = 0
    for n in list(range(1, 151)) + [227, 483, 739, 995]:
        f = 1 + 169 * 841**n
        cover = 1
        for L in range(1, 129):
            s = isqrt(L)
            seen = {}
            for i, j in product(range(s + 1), repeat=2):
                k = (i + n * j) % L
                mark = 841**i * (-169) ** (s - j)
                if k in seen:
                    common = abs(mark - seen[k])
                    break
                seen[k] = mark
            else:
                raise AssertionError("no collision")
            divisor = gcd(f, 841**L - 1)
            assert 0 < common <= 2 * (841 * 169) ** s and common % divisor == 0
            cover = lcm(cover, divisor)
            assert f % cover == 0 and cover <= (2 * (841 * 169) ** s) ** L
            checked += 1
    return checked


def known_orders():
    output = []
    for n, q in ((227, 613), (227, 794215501), (483, 6358997), (739, 61)):
        assert all(q % p for p in range(2, isqrt(q) + 1))
        assert valuation(1 + 169 * 841**n, q) == 1
        g, r = q - 1, q - 1
        p = 2
        divisors = []
        while p * p <= r:
            if r % p == 0:
                divisors.append(p)
            while r % p == 0:
                if pow(841, g // p, q) == 1:
                    g //= p
                r //= p
            p += 1
        if r > 1:
            divisors.append(r)
            if pow(841, g // r, q) == 1:
                g //= r
        check_order(841, g, q, divisors)
        assert (1 + 169 * pow(841, n + g, q)) % q == 0
        output.append((n, q, g))
    return output


if __name__ == "__main__":
    total, lifted = benchmark()
    print(
        "PASS",
        total,
        "composite prefixes including",
        lifted,
        "steps with nontrivial lifting weights",
    )
    print("PASS", partial_summation(), "partial summation prefixes")
    print("PASS", short_returns(), "short relations for squarefree divisors")
    print("PASS exact returns (n, q, order)", known_orders())
