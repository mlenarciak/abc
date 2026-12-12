"""Integral controls and modular rank tests for two-divisibilities.tex."""

from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt


def residue_obstruction():
    q = 401
    assert all(q % p for p in range(2, isqrt(q) + 1))
    assert pow(841, 5, q) == pow(841, 5, 25) == 1
    assert 13**2 * 29**2 % 8 == 1
    for r in range(5):
        f = 1 + 169 * 841**r
        y = 1 + 377 * 841**r
        assert y % 5 == 3 and f % 25 == (20 + 10 * r) % 25
        assert (f % 25 == 0) == (r == 3)
        if r == 3:
            assert pow(f, 200, q) == 1
        assert pow(y, 200, q) == q - 1
    for i, j in product(range(3), range(2)):
        if (i + j) % 2:
            assert (1 + 13**i * 29**j) % 8 == 6


def square_classes():
    num = 0
    for n in range(1, 56):
        f = 1 + 169 * 841**n
        for i, j in product(range(3), range(2 * n + 1)):
            y = 1 + 13**i * 29**j
            if y < f:
                assert isqrt(f * y) ** 2 != f * y
                num += 1
    return num


def complementary():
    total = upper = 0
    for n in range(1, 151):
        B = 1 + 169 * 841**n
        for p in (5, 13, 17, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113):
            m, rem = divmod(B, p * p)
            if rem:
                continue
            for j in range(2 * n + 1):
                Q = 29**j
                Y = 169 * 29 ** (2 * n - j)
                for a, b, c, d in (
                    (1, 1, 1, 1),
                    (1, -1, 1, 1),
                    (3, 2, 13, -1),
                    (-1, 5, 169, 17),
                ):
                    if c * Q == d or a * p == b:
                        continue
                    D = gcd(a * p - b, c * Q - d)
                    e = c * (m * b * b - a * a) - a * a * d * Y
                    assert e % D == 0
                    if e == 0:
                        H = b * b * c * c * m
                        assert (
                            H == a * a * c * (c + d * Y)
                            and B * H == (b * c * m * p) ** 2
                        )
                        if (a, abs(b), c, d) == (1, 1, 1, 1):
                            assert Y == B - 1
                    total += 1
                    upper += j > n and D > 1
    assert upper > 0
    return total, upper


def costs():
    # Keep both the linear term in the discriminant and the strict
    # lower bound for w when testing integer r and b.
    checked = survivors = 0
    for N in range(1, 201):
        for r in range((3 * N + 7) // 8, N // 2 + 1):
            s = Fraction(16 * r, N)
            w = Fraction(32, 45) * s
            qmax = 16 - w
            assert s * s / 8 + w * w / qmax > s
            for b in range(1, r + 2):
                checked += 1
                if b * qmax <= N * w or (
                    b > 1 and w * N * (b - 1) >= 16 * r * (N - 2 * r)
                ):
                    continue
                assert b == r and Fraction(2, 3) < w * N / (16 * b) < qmax / 16 < s / 8
                assert (2 + w * N / (16 * b)) * r > N
                survivors += 1
    assert survivors > 0
    return checked, survivors


def rank_test(N, r, k, ell, u=7, modulus=1009):
    # Columns are X^h B^a Y^i with the required order at (-1,0) in (T,Y).
    # At (u,1) in (X^ell,Y), expand X^e in the basis
    # X^(e mod ell) (X^ell-u)^v. Keep derivatives of total degree < r.
    basis = {}
    cols = 0
    for i in range(N + 1):
        a = max(0, r - i // 2)
        max_h = (2 * k * (r * (N - i) - a * N)) // N
        for h in range(max_h + 1):
            col = {}
            for t in range(a + 1):
                power, x = divmod(h + 2 * k * t, ell)
                for j in range(min(i, r - 1) + 1):
                    for v in range(min(power, r - 1 - j) + 1):
                        row = (j, v, x)
                        y = (
                            comb(a, t)
                            * comb(i, j)
                            * comb(power, v)
                            * pow(u, power - v, modulus)
                        )
                        col[row] = (col.get(row, 0) + y) % modulus
            cols += 1
            while col:
                pos = min(col)
                z = col[pos]
                if not z:
                    del col[pos]
                elif pos in basis:
                    for key, val in basis[pos].items():
                        col[key] = (col.get(key, 0) - z * val) % modulus
                else:
                    inv = pow(z, -1, modulus)
                    basis[pos] = {
                        key: val * inv % modulus for key, val in col.items() if val
                    }
                    break
    return cols, len(basis)


def perturbation():
    full = 0
    for N, r in ((5, 2), (8, 3), (10, 4), (13, 5), (16, 6), (21, 8)):
        for k, ell in ((7, 10), (9, 13), (11, 16), (15, 22)):
            rho, z = Fraction(r, N), Fraction(ell, 2 * k)
            assert z < 2 * rho and 2 + z > 1 / rho
            for j in range(1, r + 1):
                x = 1 - z
                assert 2 * j + (j + 1) * z - 1 > (j - x) / rho
            columns, rank = rank_test(N, r, k, ell)
            assert columns == rank > 0
            full += 1
    # At u=0 the construction has the nonzero solution (Y^2-1-T)^r.
    columns, rank = rank_test(8, 3, 9, 13, u=0)
    assert columns == rank + 1
    return full


if __name__ == "__main__":
    residue_obstruction()
    print("PASS square class controls", square_classes())
    print(
        "PASS complementary divisibilities and nontrivial upper half cases",
        *complementary(),
    )
    print("PASS multiplicity triples and surviving equal indices", *costs())
    print("PASS full column rank tests", perturbation(), "and one rank drop by one")
