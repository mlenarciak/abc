#!/usr/bin/env python3
"""Check the exterior root orientation on signed words and the finite 739 bounds."""

from functools import lru_cache
from itertools import product
from math import gcd


U = 13 * 29**739
N = U * U + 1


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def legendre(a, q):
    value = pow(a % q, (q - 1) // 2, q)
    assert value in (0, 1, q - 1)
    return -1 if value == q - 1 else value


def jacobi(a, n):
    assert n > 0 and n % 2
    a %= n
    result = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                result = -result
        if a % 4 == n % 4 == 3:
            result = -result
        a, n = n % a, a
    return result if n == 1 else 0


def digit_word(a, r):
    f = 1 + a * r
    x, y, z, v = 1, 0, 0, 1
    for digit in (a, a * f**3, a * f, a * f**2):
        x, y, z, v = x * digit + y, x, z * digit + v, z
    assert x * v - y * z == 1
    p = x * x + y * y
    trace = (a * f**4 + r) * p + 2 * (x * z + y * v)
    return f, p, trace


def word_controls():
    counts = {1: 0, -1: 0}
    for a in range(2, 66, 2):
        for r in range(-64, 66, 2):
            if r == 0:
                continue
            f, p, trace = digit_word(a, r)
            if trace % 16 != 2:
                continue
            assert f % 8 == 1 and gcd(a, f) == 1
            sign = 1 if f > 0 else -1
            counts[sign] += 1
            assert (a * a - trace * a - 1) % abs(f) == 0
            assert jacobi(a, abs(f)) == 1
            assert jacobi(r, abs(f)) == sign
            orient = 1
            for q, e in factors(abs(f)).items():
                assert (a + r - trace) % q == 0
                orient *= legendre(a, q)**e
            assert orient == 1
            h = abs(a - r) // 2
            assert h % 2 and gcd(p, f) == gcd(1 + a*a, h)
            assert jacobi(p, abs(f)) == jacobi(1 + a*a, h)

    # Individual symbols may be negative even though their product is positive.
    for a, r, primes in ((2, 16, (3, 11)), (2, -80, (3, 53))):
        f, _, trace = digit_word(a, r)
        assert trace % 16 == 2 and abs(f) == primes[0] * primes[1]
        assert all(legendre(a, q) == -1 for q in primes)
    return counts


@lru_cache(maxsize=None)
def roots(q):
    # Enumerate both roots independently of any square-root implementation.
    u = U % q
    result = tuple(a for a in range(1, q) if (a*a - 2*u*a - 1) % q == 0)
    assert len(result) == 1 + legendre(N, q)
    for a in result:
        assert (-pow(a, -1, q)) % q in result
    if q % 4 == 1:
        imaginary = [i for i in range(1, q) if (i*i + 1) % q == 0]
        assert len(imaginary) == 2
        for a, i in product(result, imaginary):
            assert ((a+i)**2 - 2*a*(u+i)) % q == 0
            if (u+i) % q:
                assert legendre(a, q) == legendre(2*(u+i), q)
    return result


def admitted(w, parity, sign):
    if gcd(w, 2*13*29*5*61) != 1:
        return False, False
    if (sign * 13**parity * 29 * w) % 8 != 1:
        return False, False
    if legendre(w, 5) != (-1)**parity or legendre(w, 61) != -1:
        return False, False
    fs = factors(w)
    if any(e != 1 for e in fs.values()):
        return False, False
    orientations = {1}
    for q in fs:
        # On this entire bounded enumeration only 5 and 61 divide N beyond 2.
        assert N % q
        choices = {legendre(a, q) for a in roots(q)}
        orientations = {v * c for v in orientations for c in choices}
    return bool(orientations), 1 in orientations


def benchmark():
    assert U % 8 == 1 and all(N % q == 0 and N % (q*q) for q in (5, 61))
    assert {q for q in range(3, 510, 2) if factors(q) == {q: 1} and N % q == 0} == {5, 61}
    table = {
        7: ((2, 1), (3, -1)), 11: ((3, 1), (7, -1)),
        17: ((3, -1), (11, -1)), 193: ((117, -1), (160, -1)),
        389: ((57, -1), (116, -1)), 433: ((98, 1), (243, 1)),
        509: ((83, 1), (417, 1)),
    }
    assert all(legendre(a, q) == 1 for q in (13, 29) for a in roots(q))
    for q, expected in table.items():
        assert tuple((a, legendre(a, q)) for a in roots(q)) == expected
    # At 509 the fixed simplest-quartic sign and the root orientation differ.
    assert {legendre(1+a*a, 509) for a in roots(509)} == {-1}

    limits = {(1, 0): 509, (1, 1): 433, (-1, 0): 11, (-1, 1): 7}
    old_lists = {(1, 0): [389, 509], (1, 1): [17, 193, 433],
                 (-1, 0): [11], (-1, 1): [7]}
    for (sign, parity), limit in limits.items():
        old, revised = [], []
        for w in range(1, limit + 1):
            before, after = admitted(w, parity, sign)
            if before:
                old.append(w)
            if after:
                revised.append(w)
        assert old == old_lists[sign, parity] and revised == [limit]
        print(f"F sign {sign:+d}, 13-exponent parity {parity}: prior {old}, oriented {revised}")
    for q in (7, 11, 17, 193, 389, 433, 509):
        print(f"q={q:3}, U mod q={U % q:3}, roots and signs {table[q]}")


if __name__ == "__main__":
    benchmark()
    print("Exact digit-word controls by sign of F:", word_controls())
