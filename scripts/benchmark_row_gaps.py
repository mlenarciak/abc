#!/usr/bin/env python3
"""Replay the squareclass and common-divisor examples in Note 50."""

from itertools import combinations, product
from math import gcd, isqrt, prod


def signed_row(exponent: int, sign: int = -1) -> int:
    return 169 * 29 ** (2 * exponent) - sign


def short_lattice_vector(exponent: int, gap: int) -> tuple[int, int]:
    """Find a nonzero (r, s) with s = exponent*r mod gap by a box collision."""
    residues: dict[int, tuple[int, int]] = {}
    coordinates = range(isqrt(gap) + 1)
    for r, s in product(coordinates, repeat=2):
        residue = (s - exponent * r) % gap
        if residue in residues:
            previous_r, previous_s = residues[residue]
            return r - previous_r, s - previous_s
        residues[residue] = r, s
    raise AssertionError("The box has more points than residue classes")


def check_common_divisors() -> int:
    comparisons = 0
    for gap in range(1, 81):
        step = 29 ** (2 * gap)
        bound = 377 ** (2 * isqrt(gap)) + 1
        for exponent in range(61):
            r, s = short_lattice_vector(exponent, gap)
            quotient, remainder = divmod(s - exponent * r, gap)
            assert remainder == 0 and (r, s) != (0, 0)
            positive = 13 ** (2 * max(r, 0)) * 29 ** (2 * max(s, 0))
            negative = 13 ** (2 * max(-r, 0)) * 29 ** (2 * max(-s, 0))
            for first_sign, second_sign in product((-1, 1), repeat=2):
                first = signed_row(exponent, first_sign)
                second = signed_row(exponent + gap, second_sign)
                divisor = gcd(first, second)
                sign_ratio = first_sign * second_sign
                assert divisor == gcd(first, step - sign_ratio)
                # Reduce exponents modulo two to keep negative sign powers integral.
                sign = first_sign ** (r % 2) * sign_ratio ** (quotient % 2)
                numerator = sign * positive - negative
                assert numerator % divisor == 0 and divisor <= abs(numerator) <= bound
                comparisons += 1
    assert gcd(signed_row(3), signed_row(28)) == 250
    return comparisons


def check_square_products() -> int:
    comparisons = 0
    for start in (10, 25, 45, 80):
        block = range(start, start + 8)
        rows = {exponent: signed_row(exponent) for exponent in block}
        for size in range(1, len(block) + 1):
            for subset in combinations(block, size):
                span = subset[-1] - subset[0]
                if 2 * subset[0] >= size * (2 * span + 3):
                    value = prod(rows[exponent] for exponent in subset)
                    assert isqrt(value) ** 2 != value
                    comparisons += 1
    return comparisons


def check_progression_witness() -> list[str]:
    exponents = [3299, 3555, 3811, 4067]
    assert all((exponent - 227) % 256 == 0 for exponent in exponents)
    assert 2 * exponents[0] >= len(exponents) * (2 * (exponents[-1] - exponents[0]) + 3)
    sign_matrix = []
    for prime in (3, 11, 19, 31):
        signs = []
        for exponent in exponents:
            residue = (1 + 169 * pow(29, 2 * exponent, prime)) % prime
            symbol = pow(residue, (prime - 1) // 2, prime)
            assert symbol in (1, prime - 1)
            signs.append("+" if symbol == 1 else "-")
        sign_matrix.append("".join(signs))
    assert sign_matrix == ["----", "++--", "--+-", "+--+"]
    # Every nonempty subset of columns has odd minus-sign parity in some row.
    for size in range(1, len(exponents) + 1):
        for columns in combinations(range(len(exponents)), size):
            assert any(sum(row[col] == "-" for col in columns) % 2 for row in sign_matrix)
    return sign_matrix


if __name__ == "__main__":
    print(f"Signed gcd comparisons: {check_common_divisors()} (including gcd(F_3,F_28) = 250)")
    print(f"Square-product comparisons: {check_square_products()}")
    print(f"Four independent squareclasses: {' '.join(check_progression_witness())}")
    print("PASS")
