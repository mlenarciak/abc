"""Finite identities for the sparse-residue argument, with exact rationals.

It checks the scaled row changes, the pressure bound, and extraction
of congruences from ordinary or balanced digit blocks.
"""

from fractions import Fraction as R
from math import comb

Q = 29


def power_rows(n, p, a, b, k, N):
    """Check all coordinates of the upper-power shear, including i<0."""
    P = 1 + 169 * Q ** (2 * n)
    assert P % (p * p) == 0
    z = R(a, b)
    X = round(p * z)
    ell = [max(0, j - k + 1) // 2 for j in range(N + 1)]
    rows = [P ** ell[j] * R(p) ** (k - j) * X**j for j in range(N + 1)]
    assert all(v.denominator == 1 for v in rows)
    for j in range(N + 1):
        scaled = [
            comb(j, t) * (-z) ** (j - t) * P ** (ell[j] - ell[t]) for t in range(j + 1)
        ]
        assert scaled[-1] == 1
        value = sum(scaled[t] * rows[t] for t in range(j + 1))
        assert value == P ** ell[j] * R(p) ** (k - j) * (X - p * z) ** j
    return N + 1


def pressure(s, eps, N):
    k = (1 - s) * N
    k = k.numerator // k.denominator
    m = N - k
    assert s * k * k + (1 - s) * m * m - s * (1 - s) * N * N == (k - (1 - s) * N) ** 2
    assert eps * N >= 8
    b = s * (1 - s) + eps
    lhs = 2 * sum(
        s * (k - j) + 2 * (max(0, j - k + 1) // 2) - b * j for j in range(N + 1)
    )
    upper = s * k * (k + 1) + (1 - s) * m * (m + 1) + 2 * (m + 1) - b * N * (N + 1)
    assert lhs <= upper < 0


def block(x, t, length, balanced):
    low = x % Q**t
    if balanced and 2 * low > Q**t:
        low -= Q**t
    power = Q ** (t - length)
    rest = low % power
    if balanced and 2 * rest > power:
        rest -= power
    return (low - rest) // power


def shifted(x, t1, t2, coeff, length, balanced):
    v1 = block(x, t1, length, balanced)
    v2 = block(x, t2, length, balanced)
    if (v1 + coeff * v2) % Q**length != 0:
        return 0
    z = x * (R(1, Q**t1) + R(coeff, Q**t2))
    assert abs(z - round(z)) <= R(1 + abs(coeff), Q**length)
    return 1


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the exact checks are enabled.")
    rows = costs = checks = 0
    for n in range(1, 81):
        for p in range(2, 1001):
            if (1 + 169 * pow(Q, 2 * n, p * p)) % (p * p):
                continue
            for k in (0, 3, 10):
                for a, b in ((Q**n + 2, Q**n - 7), (35, 91), (2, 5), (1, Q**n)):
                    rows += power_rows(n, p, a, b, k, 11)
    for i in range(1, 41):
        for eps in (R(1, 10), R(1, 20), R(1, 40)):
            pressure(R(i, 40), eps, 8 * eps.denominator)
            costs += 1
    for n in range(1, 21):
        for x in (Q**n + 2, (Q**n - 1) // 2, Q**n - 1, 7 ** (2 * n), 123456789):
            for mode in (False, True):
                for t in range(4, 14):
                    for step in (1, 3, 5):
                        for c in (-1, 1, -(Q**step), 2):
                            checks += shifted(x, t, t + step, c, 4, mode)
    print(
        "PASS",
        rows,
        "scaled rows,",
        costs,
        "pressure checks,",
        checks,
        "block congruences",
    )


if __name__ == "__main__":
    main()
