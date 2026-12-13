"""Exact sample checks for Note 00C. Only integer and rational operations.

The Lean proofs apply at every admissible scale. Exponent inequalities are
compared at the logarithmic level so the checks never construct exp(exp(K)).
"""
from fractions import Fraction as Q
from math import comb


def masks() -> None:
    for s in range(1, 150):
        assert sum((s + 1 - j) * j for j in range(1, s + 1)) == comb(s + 2, 3)
    for s in (1000, 1001, 10000, 10**10):
        assert Q(s**3, 6) <= comb(s + 2, 3) <= Q(4 * s**3, 23) - s**2


def check(s: int) -> None:
    assert s >= 10**10
    C = 4 * 10**12
    B = C * C * s**49
    g = 13 * 10**6 * s**9
    t = Q(1, C * s**18)
    A = Q(11 * B, 2 * s**3)
    lam = Q(1, 3 * s**4)
    beta = Q(1, 50000 * s**5)
    gamma = Q(1, 12000 * s)
    kappa = 4500000 * s**5
    U = s**40
    E = kappa * B
    K = 72 * 10**30 * (s**54 + s**53)
    assert B == 16 * 10**24 * s**49
    assert E == 72 * 10**30 * s**54
    assert K == E + E // s
    assert 10**32 * s**54 <= 2 * K
    assert 2 * K + s**2 + 2 <= 145 * 10**30 * s**54

    # Logarithmic boxes. The inequalities include both endpoints of the
    # grid interval containing the chosen hub of the transport schedule.
    lo, hi = (16 * s + 1) * E, (16 * s + 4) * E
    assert s**2 + comb(s + 2, 3) <= Q(4 * s**3, 23)
    assert Q(4 * s**3 * A, 23) <= B
    assert U <= A <= lo and lo * (1 + Q(1, 8 * s)) <= hi
    assert Q(4 * s**3 * hi, 23) <= g * B
    assert 1 - Q(A, 16 * s) + U <= -lam * B
    assert 13 - Q(lo, 16 * s) + U <= -E
    assert Q(hi, 16 * s) + U + s**8 <= K
    assert Q(20, s**8) <= gamma / (48 * s) == Q(1, 576000 * s**2)

    # Decoder, marked prices and wire premiums, per channel.
    assert Q(1, s**5) + 4 * beta * s**2 <= gamma / s**2
    assert (s + 3) * gamma <= Q(1, 10000)
    delta = t * t * B
    assert delta == s**13
    assert 6 * delta <= B
    assert 41 * delta <= U
    assert 43 * B - beta * kappa * B / 2 == -2 * B <= -beta * lam * B / 2
    assert beta * lam * B / 2 == Q(B, 300000 * s**9)
    assert t * (44 + g) * B == 176 * 10**12 * s**31 + 52 * 10**18 * s**40
    wire = Q(s**4, 25000000)
    assert g * wire == Q(13, 25) * s**13
    assert 3 - beta * lam * B / 2 + t * (44 + g) * B + g * wire <= -U
    assert (g + 2) * wire <= 3 * delta / 5
    assert g + 4 <= s**10
    assert s**10 * 300 * s <= delta / 100 and 1 <= delta / 100
    assert 3 * delta / 5 + 2 * delta / 100 + 2 * delta / 100 + 1 + 3 * delta < 4 * delta

    # Lower prices obtained from the weakened assumptions in PriceFloor.
    assert beta * s**5 <= Q(1, 40000)
    assert lam * s**4 <= Q(3, 8)
    assert g >= Q(8, 3) * s**4 * kappa
    assert beta * kappa / 2 >= 40 and t * g <= beta * lam / 2
    assert t * s**18 <= Q(1, 1600000000000)
    assert Q(8000000, 25000000) * 1600000000000**2 * Q(5, 3) >= 13 * 10**23
    assert 13 * 10**23 * 3200000 >= 4 * 10**30
    assert 8000000 * 1600000000000**2 * 3200000 >= 6 * 10**37
    assert E == 18 * 4 * 10**30 * s**54
    assert 2400 * 5 * 576000 * 7 == 48384000000

    # Width and gap lemmas need only k >= 40s, not an actual k = ceil(exp K).
    for k in (40 * s, 40 * s + 1, s**54, 2**12864):
        d = 1 + 9 * s * (k + 1)
        w = 1 << (d - 1).bit_length()
        assert 4 * k <= d <= w < 2 * d <= 20 * s * k and w <= k * k
        assert (1 + 3 * d) * k <= d**2 <= w**2
        assert 200 * (129 * s + 40 * w * w * B) <= 10**32 * s**51 * k * k

    # Smooth specialization bound in the accompanying geometric version.
    eta = Q(1, 16)
    eps = 1 / (Q(167, 5) + Q(321, 125))
    assert 0 < eps <= Q(1, 8)
    assert Q(1591, 500) + Q(11, 125) == Q(327, 100)
    assert Q(1591, 500) - Q(109, 100) == Q(523, 250)
    assert (Q(523, 250) + Q(109, 50) * eta) * eps + Q(43, s) <= eta


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    scales = (10**10, 10**10 + 1, 2**40, 10**15, 10**18, 10**19, 10**150)
    masks()
    for scale in scales:
        check(scale)
    print(f"PASS at {len(scales)} exact scales")
