"""Exact controls for sparse-congruences.tex."""

from fractions import Fraction
from itertools import product
from math import gcd


def multiplicities():
    # Test the integer tangent on every layer and find all possible
    # degrees where its upper bound can exceed 15/4.
    possible = set()
    tested = 0
    for N in range(2, 151):
        for r in range((3 * N + 7) // 8, N // 2 + 1):
            worst = Fraction(16 * r * (N - 2 * r) + 8 * r * (r + 1), 2 * r * N)
            assert worst == 4 - Fraction(4 * (3 * r - N - 1), N) <= 4
            if worst > Fraction(15, 4):
                possible.add((N, r))
                assert worst == 4
            for b in range(N + 1):
                assert (
                    b * (b - 1) - 2 * r * b + r * (r + 1) == (b - r) * (b - r - 1) >= 0
                )
                tested += 1
    assert possible == {(2, 1), (5, 2), (8, 3)}
    return tested


def support_loss():
    # Integral weights let us take the translate average exactly.
    checked = 0
    for first, second in ((2, 5), (5, -3), (7, 4), (12, -1)):
        for M in (31, 56, 89):
            H = M + 3
            for support in (
                ((0, 0), (1, 1)),
                ((-1, 1), (0, 2), (1, 0)),
                ((0, 0), (-1, 1), (1, -1)),
            ):
                weights = [first * a + second * b for a, b in support]
                ys = [b for a, b in support]
                width = max(weights) - min(weights)
                vertical = max(ys) - min(ys)
                assert width < M
                loss = 0
                for v in range(first):
                    original = set()
                    for y in range(H):
                        left = (v - second * y - 1) // first + 1
                        right = (v + M - second * y - 1) // first
                        original.update((x, y) for x in range(left, right + 1))
                    a, b = support[0]
                    translations = sum(
                        all((x + c - a, y + d - b) in original for c, d in support)
                        for x, y in original
                    )
                    loss += len(original) - translations
                assert loss == M * H - (M - width) * (H - vertical)
                checked += 1
    return checked


def valuation(z):
    if not z:
        raise ValueError("valuation requires a nonzero argument")
    t = 0
    while z.numerator % 29 == 0:
        t += 1
        z /= 29
    while z.denominator % 29 == 0:
        t -= 1
        z *= 29
    return t


def local_approximants():
    # The polynomial truncations are different at the two places.
    total = 0
    for n, j, r in product(range(2, 17), range(1, 6), range(8)):
        X = 29**n
        a = X**j + 3 * X ** (j + 1) + 1
        b = 5 * X ** (j + 2) + 1
        ratio = Fraction(b, a)
        for leading in (1, 3 * X ** (j + 1)):
            tail = Fraction(a - leading, leading)
            approx = Fraction(b, leading) * sum((-tail) ** i for i in range(r + 1))
            relative = (ratio - approx) / ratio
            assert relative == (-tail) ** (r + 1)
            if leading == 1:
                assert valuation(relative) == n * j * (r + 1)
            else:
                assert abs(relative) * X ** (r + 1) < 1
            total += 1
    return total


def common_divisors():
    total = 0
    for n in range(3, 121, 5):
        x = 29**n
        U = 13 * x
        m, rem = divmod(1 + U * U, 25)
        assert not rem
        p = 5
        a, b = 1 + 29 ** (n // 3), x + 2
        for C in (
            29 ** (n // 2),
            29 ** (n // 2) - 1,
            29 ** (n // 2) + 29 ** (n // 3) + 2,
        ):
            D = gcd(a * p - b, C)
            for k in range(1, 5):
                # Each shifted term has the required combined divisibility.
                for j in range(k + 1):
                    f = C ** (k - j) * (a * p - b) ** j
                    assert f % (D**k) == 0
                    assert gcd(a, D) == gcd(a, b, C)
                    total += 1
            R = Fraction(a, b)
            assert (p * R - U) * (p * R + U) == p * p * (R * R - m) + 1
    return total


if __name__ == "__main__":
    print("PASS integer layer tests", multiplicities())
    print("PASS support translation averages", support_loss())
    print("PASS geometric expansions", local_approximants())
    print("PASS congruence tests", common_divisors())
