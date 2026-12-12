"""Exact checks for midpoint-index.tex, including large integer controls."""

from math import gcd, isqrt
from random import Random


def check(m, p, U, Q, a, b, c, d):
    assert (a % 2 or b % 2) and b and min(p, m, U, a, c, Q) > 0
    assert 1 + U**2 == m * p**2 and c * Q != d and a * p > b
    A = max(a, abs(b), c, abs(d))
    D = gcd(a * p - b, c * Q - d)
    t, H = (a * p - b) // D, (c * Q - d) // D
    h, J, T = a * H, b * H - t * d, c * t
    assert h * p == T * Q + J and gcd(t, H) == 1
    C = m * b * b - a * a
    assert C and m <= 2 * A * A * abs(C) and abs(C) <= 2 * m * A * A
    large = D > 200000 * m * A**5
    assert abs(J) <= A * (abs(h) + t)
    if large:
        assert H > 0 and h * p <= 2 * T * Q and T * Q <= 2 * h * p
    else:
        assert p <= 300000 * m * A**5 * t
    cube = 28561 * U**2 % Q**3 == 0
    for k, E in ((2, 169), (3, 28561)):
        if k == 3 and not cube:
            break
        R, r = divmod(E * U**2, Q**k)
        assert not r and R > 0
        assert (E * c**k * C - a * a * d**k * R) % D == 0
        if large:
            assert abs(E * c**k * C) <= abs(a * a * d**k * R)
            assert (c * Q) ** k <= 2 * A ** (4 + k) * p**2
    if cube:
        if large:
            assert p <= 16 * A**7 * t**3
    else:
        B, r = divmod(169 * Q**3, U**2)
        assert not r and 0 < B <= 28561 * Q
        K = m * T**3 * B - 169 * h * h * T * Q + 338 * h * h * J
        assert K * p * p == T**3 * B + 169 * (3 * h * p - J) * J * J
        if large:
            assert h <= 3 * A**3 * t and abs(J) <= 4 * A**4 * t
            assert K > 0
    assert p <= max(300000 * m * A**5 * t, 250000 * A**11 * t**3)
    if m**3 <= 170**3 * p**2:
        assert p <= (51000000 * A**5 * t) ** 3
    return cube, large


def rows():
    rng = Random(377)
    primes = [q for q in range(2, 1200) if all(q % z for z in range(2, isqrt(q) + 1))]
    total = cubes = composites = 0
    for n in range(1, 501):
        U = 13 * 29**n
        F = 1 + U * U
        root = 1
        hits = []
        rest = F
        for p in primes:
            while rest % (p * p) == 0:
                hits.append(p)
                root *= p
                rest //= p * p
        if root > 1:
            hits.append(root)
            composites += root not in primes
        for p in sorted(set(hits)):
            m = F // (p * p)
            for i in range(3):
                for j in sorted(
                    {
                        0,
                        1,
                        n,
                        n - 1,
                        2 * n // 3,
                        min(n, 2 * n // 3 + 1),
                        rng.randrange(n + 1),
                    }
                ):
                    Q = 13**i * 29**j
                    coefs = [
                        (1, 1, 1, 0),
                        (1, 1, 1, 1),
                        (1, -1, 1, -1),
                        (1, 1, 1, -1),
                        (1, -1, 1, 1),
                    ]
                    coefs.extend(
                        (
                            rng.randrange(1, 14),
                            rng.randrange(-15, 16),
                            rng.randrange(1, 14),
                            rng.randrange(-14, 15),
                        )
                        for _ in range(9)
                    )
                    for a, b, c, d in coefs:
                        if not b or not (a % 2 or b % 2) or a * p <= b or c * Q == d:
                            continue
                        cube, _ = check(m, p, U, Q, a, b, c, d)
                        cubes += cube
                        total += 1
    assert composites and 0 < cubes < total
    return total, cubes, composites


def pell():
    # Keep only the cleared ratio conditions. These examples exercise
    # the large-D branch without requiring U to have the benchmark support.
    positive = total = largest = 0
    for q in (1, 3, 7, 13, 29):
        m = q * q + 1
        U, p = 1, 0
        for i in range(1, 88):
            U, p = q * U + m * p, U + q * p
            if i < 3 or i % 2 == 0:
                continue
            assert U * U + 1 == m * p * p
            for sign in (-1, 1):
                cube, large = check(m, p, U, U, 1, 1, 1, sign * q)
                if large:
                    assert not cube
                    positive += 1
                    largest = max(largest, len(str(gcd(p - 1, U - sign * q))))
                total += 1
    assert positive > 0 and largest > 30
    return total, positive, largest


if __name__ == "__main__":
    total, cubes, composites = rows()
    print("PASS", total, "checks including", cubes, "with integral scaled cubic ratio")
    print("PASS", composites, "indices with a composite square divisor tested")
    total, positive, largest = pell()
    print(
        "PASS",
        total,
        "Pell checks including",
        positive,
        "large common divisors, up to",
        largest,
        "digits",
    )
