"""Exact controls for common divisors of signed neighbors. No packages required."""

from itertools import product
from math import gcd, isqrt

B = 841


def primes(first, end):
    return [
        p for p in range(first, end + 1) if all(p % q for q in range(2, isqrt(p) + 1))
    ]


def ord29(x):
    assert x
    v = 0
    while x % 29 == 0:
        v += 1
        x //= 29
    return v


def pell():
    assert 170 % 29 == 5**2 and (13 + 5) ** 2 % 29 == 5
    assert pow(5, 7, 29) == 28
    num = 0
    for r in range(10):
        a = 13 * 29**r
        m = a * a + 1
        x, y = 1, 0
        for k in range(1, 871):
            x, y = a * x + m * y, x + a * y
            if k % 2:
                assert x * x - m * y * y == -1
                assert ord29(x) == (r + ord29(k) if r else 0)
                num += 1
    return num


def ratios(bound):
    values = [169 * B**n + 1 for n in range(bound + 1)]
    num = 0
    for n, u in enumerate(values):
        for v in values[:n]:
            # Test the stronger rational-square exclusion without large squares.
            z = gcd(u, v)
            assert isqrt(u // z) ** 2 != u // z or isqrt(v // z) ** 2 != v // z
            num += 1
    return num


def hits(limit, bound):
    ps = primes(2, limit)
    v = 1
    for n in range(1, bound + 1):
        v *= B
        f = 169 * v + 1
        root = 1
        rem = f
        for p in ps:
            while rem % (p * p) == 0:
                rem //= p * p
                root *= p
                yield n, p, f // (p * p)
        if root > 1 and root not in ps:
            yield n, root, rem


def check(p, m, q, y):
    assert q > 1 and y > 0 and q * y + 1 == m * p * p and m != y + 1
    T = gcd(q, y)
    assert min(q, y) <= 169 * T
    for eps, sigma in product((-1, 1), repeat=2):
        d = gcd(p - eps, q - sigma)
        t = (p - eps) // d
        Q, Y, D, e = sigma * q, sigma * y, sigma * d, sigma * eps
        assert (Q - 1) % D == 0 and (Y + 1 - m) % D == 0
        H, L = (Q - 1) // D, (Y + 1 - m) // D
        assert H > 0 and L != 0 and m >= 10
        W = m * t * t + H * L - 2 * e * t * (H + L)
        assert D * D * W == 2 * Q * Y + Q * (1 - m - 2 * e * t * D) - Y * (
            1 + 2 * e * t * D
        )
        assert W % T == 0
        k = m * t * t - H * L
        assert D * k == H * (m - 1) + L - 2 * e * m * t
        assert Q * k == m * (H - e * t) ** 2 - H**2
        assert Y * k == (m * t - e * L) ** 2 - m * t * t
        assert p <= 10000 * m * t**4
        if d > 3 * m:
            assert L > 0 and H * L <= 16 * m * t * t and abs(W) < 52 * m * t**3
    return 4


def benchmark(n, p, m):
    assert 1 + 169 * B**n == m * p * p
    assert m % 24 == 2 and m >= 26 and p > 1
    count = 0
    for a in range(3):
        q, y = 13**a, 13 ** (2 - a) * B**n
        for _ in range(2 * n + 1):
            if q != 1:
                count += check(p, m, q, y)
                if p**4 >= 29 ** (3 * n):
                    for e, s in product((-1, 1), repeat=2):
                        t = (p - e) // gcd(p - e, q - s)
                        assert 29**n <= 1700000**4 * t**16
            q *= 29
            y //= 29
    return count


def large_squares():
    # Keep one radicand m fixed and vary the odd power of a Pell unit.
    # The balanced factorization satisfies the abstract hypotheses.
    # The unbalanced one tests the exclusion of m=Y+1.
    good = failures = 0
    for a in (3, 5, 13, 377):
        m = a * a + 1
        x, p = 1, 0
        for k in range(1, 102):
            x, p = a * x + m * p, x + a * p
            if k % 2 == 0 or p <= 10000 * m:
                continue
            assert x % a == 0 and x * x + 1 == m * p * p
            good += check(p, m, x, x)
            q, y = (x // a) ** 2, a * a
            assert q * y + 1 == m * p * p and y + 1 == m
            for e in (-1, 1):
                t = (p - e) // gcd(p - e, q - 1)
                assert a * a % t == 0
                failures += p > 10000 * m * t**4 and min(q, y) <= 169 * gcd(q, y)
    assert failures > 0
    return good, failures


if __name__ == "__main__":
    print("PASS", pell(), "odd Pell powers")
    print("PASS", ratios(220), "pairs of rational quotients")
    data = sorted(row for row in set(hits(2000, 500)) if row[0] <= 180 or row[1] > 25)
    composite = sum(any(p % d == 0 for d in range(2, isqrt(p) + 1)) for _, p, _ in data)
    assert composite and len(data) >= 5
    print(
        "PASS",
        len(data),
        "square divisors including",
        composite,
        "composites and",
        sum(benchmark(*row) for row in data),
        "signed common divisor tests",
    )
    good, failures = large_squares()
    print(
        "PASS",
        good,
        "large square controls and",
        failures,
        "counterexamples after dropping the cofactor condition",
    )
