"""Independent exact-arithmetic spot checks of the local power comparisons."""
from fractions import Fraction as Q


def check(s: int) -> None:
    assert s >= 10**10
    aperture, beta = Q(1, s**5), Q(1, 50000 * s**5)
    gamma, rho = Q(1, 12000 * s), Q(1, s**2)
    assert (s + 3) * gamma <= Q(1, 10000)
    assert aperture + 4 * s**2 * beta <= rho * gamma

    B, lam, kappa = s**54, Q(1, 128 * s**4), 110000000 * s**5
    g, t = 8000000000 * s**9, Q(1, s**20)
    gain = t**2 * B
    assert gain == s**14
    assert g + 4 <= s**10
    assert (g + 4) * s**4 <= gain
    assert 1 + 300 * s**11 <= 2 * gain
    assert g + 1 <= gain / Q(2)
    horizontal = beta * lam * B / 2
    vertical = t * (1002 + g) * B
    assert horizontal == Q(s**45, 12800000)
    assert 1001 * B - beta * kappa * B / 2 == -99 * B <= -horizontal
    assert 3 - horizontal + vertical + g * s**4 <= -(s**43)

    E, U, A = kappa * B, s**40, Q(s**51, 5)
    lo, hi = (16 * s + 1) * E, (16 * s + 4) * E
    grid = 1 + Q(1, 8 * s)
    assert 0 < U <= A <= lo <= grid * lo <= hi
    assert 4 * s**3 * A <= B
    assert 4 * s**3 * hi <= g * B
    assert 1 - A / (16 * s) + U <= -lam * B
    assert 13 - Q(lo, 16 * s) + U <= -E
    assert Q(hi, 16 * s) + U + s**8 <= 110000000 * (s**59 + s**58)
    assert Q(20, s**8) <= Q(1, 576000 * s**2)
    assert 2400 * 5 * 576000 * 7 == 48384000000
    assert 1000 * B <= s**59
    assert 300 <= 7 * 59
    assert (Q('2.092') + Q('2.18') / 16) / Q('35.968') + Q(43, s) <= Q(1, 16)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    scales = [10**10, 10**10 + 1, 2**40, 10**18 + 1, 10**30, 10**100]
    for s in scales:
        check(s)
    print(f"PASS at {len(scales)} exact scales")
