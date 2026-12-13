"""Independent finite checks for the two exact search predicates."""

from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt

LIMIT = 2000


def radicals(bound):
    table = [1] * (bound + 1)
    for p in range(2, bound + 1):
        if table[p] == 1:
            for m in range(p, bound + 1, p):
                table[m] *= p
    return table


def possible_primes(bound):
    # For r,s odd, F/2 < bound**4. All its prime divisors are 1 mod 8.
    end = 1 << ((4 * bound.bit_length() + 2) // 3)
    assert end**3 > bound**4
    return [
        (p, p**3)
        for p in range(17, end + 1, 8)
        if all(p % d for d in range(3, isqrt(p) + 1, 2))
    ]


def decompose(f, primes):
    """Given f = r^4 + s^4 for coprime odd r,s, return D and Y in f = D Y²."""
    assert f % 16 == 2
    d, y, u = 2, 1, f // 2
    for p, cube in primes:
        if cube > u:
            break
        if u % p:
            continue
        while u % (p * p) == 0:
            u //= p * p
            y *= p
        if u % p == 0:
            u //= p
            d *= p
    # The remaining factor has at most two prime factors with multiplicity.
    v = isqrt(u)
    if v * v == u:
        y *= v
    else:
        d *= u
    assert d * y**2 == f
    return d, y


def table(bound):
    rad = radicals(2 * bound)
    primes = possible_primes(bound)
    rows = []
    count = 0
    for r in range(3, bound + 1, 2):
        if r % 3 == 0:
            continue
        for s in range(1, r, 2):
            if s % 3 == 0 or gcd(r, s) != 1:
                continue
            count += 1
            j = rad[r] * rad[s] * rad[r - s] * rad[r + s] // 2
            d, y = decompose(r**4 + s**4, primes)
            if (j**2 * d) ** 8 < r**63:
                rows.append((r, s, j, d, y))
    return count, rows


def main():
    parameter = 170667
    eta = Fraction(64000, parameter)
    assert 8 * (1 - eta) - 5 == Fraction(1, parameter)
    assert Fraction(64000, parameter - 1) >= Fraction(3, 8)
    assert 2**24 > 96 * parameter
    for p in range(1, 39):
        for q in range(1, 41):
            m = max(128001, (512000 * q - 1) // p + 1)
            assert m * p >= 512000 * q
            assert m == 128001 or (m - 1) * p < 512000 * q
    for t in (0, 1, 1361, 1362, 1363, 2897, 2898, 2899, 2**24):
        count = (max(0, t - 6 * 227) + 1535) // 1536
        assert 6 * (227 + 256 * count) >= t
        assert not count or 6 * (227 + 256 * (count - 1)) < t

    count, rows = table(LIMIT)
    assert (count, len(rows)) == (202930, 127)
    assert sum(row[-1] > 1 for row in rows) == 45
    assert sum(row[1] == 1 for row in rows) == 31
    checks = [sum(a**3 for a in col) for col in zip(*rows, strict=True)]
    assert checks == [
        174035415609, 24259252499, 1862460660373461304412479607592,
        11357440189550967698864107683747219871928, 1722842352887,
    ]
    text = "".join(",".join(map(str, row)) + "\n" for row in rows)
    digest = sha256(text.encode("ascii")).hexdigest()
    assert digest == "98939994224bc63fdbebec144328a135d5bbeee5193e2c21701ca5b49f840cc5"

    def score(row):
        r, _, j, d, _ = row
        return Fraction(r**63, (j**2 * d) ** 8)

    best = max(rows, key=score)
    assert best == (1331, 113, 28765506, 67538, 6817)
    assert sum(score(z) == score(best) for z in rows) == 1
    print(f"Checked {count} pairs, {len(rows)} exceptions. Maximum at {best[:2]}.")
    print(f"SHA-256 of rows {digest}")


if __name__ == "__main__":
    main()
