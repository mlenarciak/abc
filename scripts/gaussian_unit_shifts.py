"""Check the Gaussian unit-shift bounds using exact integer arithmetic."""
from fractions import Fraction
from math import comb, isqrt

# Each triple gives the coefficient and the powers of z and m, respectively.
P72 = [
    (-125706000, 0, 0), (51219200, 1, 0), (-8404760, 2, 0), (126727020, 2, 1),
    (-9408, 3, 0), (-51539072, 3, 1), (595, 4, 0), (8474375, 4, 1),
    (-81004000, 0, 1), (19522300, 0, 2), (-1567500, 0, 3), (649740, 0, 4),
    (21420, 0, 5), (-357, 0, 6), (7, 0, 7), (150640000, 1, 1),
    (-5940480, 1, 2), (-5445440, 1, 3), (-1782144, 1, 4), (-159936, 1, 5),
    (85292284, 2, 2), (-13089874, 2, 3), (5141070, 2, 4), (-153039040, 3, 2),
]
P2 = [
    (21, 2, 0), (-672, 1, 2), (-960, 1, 1), (-160, 1, 0), (1, 0, 4),
    (-15, 0, 3), (210, 0, 2), (1050, 0, 1), (525, 0, 0),
]


def taylor_coefficient(terms, e_power, shift_power):
    """Coefficient of E^e (z-1)^s in z^(2n) P(z,(1+E)/z²), n=deg_m P."""
    n = max(j for _, _, j in terms)
    return sum(c * comb(j, e_power) * comb(2*n + i - 2*j, shift_power)
               for c, i, j in terms)


def max_weight(i, j, endpoints):
    return max(i*t + j*(2 - 2*t) for t in endpoints)


def check_bounds():
    for terms, orders in [(P72, [16, 7]), (P2, [8])]:
        for e_power, order in enumerate(orders):
            assert all(taylor_coefficient(terms, e_power, s) == 0 for s in range(order))
    assert taylor_coefficient(P2, 0, 8) == 30
    assert taylor_coefficient(P2, 1, 0) == -875
    assert sum(c for c, _, j in P72 if j == 0) % 2 == 1

    left = (Fraction(3, 4), Fraction(7, 9))
    right = (Fraction(7, 9), Fraction(8, 9))
    coefficient_sum = Fraction(0)
    for c, i, j in P72:
        gap = Fraction(32, 9) - max_weight(i, j, left)
        assert gap >= 0
        saving = int(Fraction(227, 2) * gap)
        coefficient_sum += Fraction(abs(c) * 14**j, 29**saving)
    assert coefficient_sum <= 118641584 and 118641584**9 < 29**56
    assert all(max_weight(i, j, right) <= Fraction(16, 9) for _, i, j in P2)
    assert sum(abs(c) * 14**j for c, _, j in P2) == 281294 < 29**4
    assert 15**9 < 29**8


def check_square_divisor_control():
    r, s = -86, 29
    p = r*r + s*s
    assert p == 8237 and all(p % q for q in range(2, isqrt(p) + 1))
    b = 227 + 256*12645391
    modulus = p*p
    u = 13 * pow(29, b, modulus)
    real, imag = r*r - s*s, 2*r*s
    # (U+i) times the conjugate of (r+is)^2 has both coordinates zero mod p².
    assert (u*real + imag) % modulus == (real - u*imag) % modulus == 0
    assert (r-1) % 29 == s % 29 == 0 and s % (29**2) != 0
    assert p**4 < 29**30 and 30 < 3*b


if __name__ == "__main__":
    check_bounds()
    check_square_divisor_control()
    print("Gaussian unit shifts: both polynomial bounds and the square-divisor control passed.")
