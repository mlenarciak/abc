"""Check the period-seven bounds, residue certificate, and continued-fraction identities."""

from collections import Counter
from math import isqrt


K = 288 * 13**3
MIN_TRACE = 13 * 29**227
SIEVE_PRIMES = (2, 3, 5, 7, 13, 17, 37, 61, 67, 97, 673)


def period_seven_values(a, b, c, twice_integer_part):
    """Return (p, 2U) from the six palindromic digits a,b,c,c,b,a."""
    s = a*b + 1
    y = c*s + a
    denominator = y*y + s*s
    twice_trace = twice_integer_part*denominator + 2*((b*c + 1)*y + b*s)
    return denominator, twice_trace


def check_trace_bounds():
    w = 3*K
    e_max = max(K*(1 + 2*w) + w, 2*K*w)
    linear = 2*e_max**2*w + e_max*w + 2*e_max*w**3 + e_max*K + w*K
    constant = e_max**2 + 2*e_max*w**2 + e_max + w + w*K + w**4 + K**2
    a_max = 1 + max(linear, constant)
    b_max = a_max*e_max
    d_max = b_max*w + e_max
    t_max = (a_max*d_max + w)//2
    c_max = (a_max + 1)*w + 2
    positive_bound = period_seven_values(a_max, b_max, c_max, 2*t_max)[1]//2

    # Use the same conservative bound as the Lean certificate.
    r_max = isqrt(K) + 1
    assert r_max == 796 and K < r_max**2
    e_max = K**2
    a_max = e_max
    b_max = a_max*e_max
    d_max = e_max*(1 + r_max*a_max)
    t_max = (a_max*d_max + r_max)//2
    unequal_bound = period_seven_values(a_max, b_max, 2*t_max, 2*t_max)[1]//2

    assert max(positive_bound, unequal_bound) < MIN_TRACE
    digits = tuple(len(str(n)) for n in (positive_bound, unequal_bound, MIN_TRACE))
    assert digits == (310, 183, 334)
    print("Trace ceilings have 310 and 183 digits. The minimum benchmark trace has 334.")


def check_residue_sieve():
    assert 86**3 > K and 673**4 < 29**(3*227)
    remaining = {(r, j) for r in range(1, 87) for j in range(3)}
    counts = []
    for prime in SIEVE_PRIMES:
        assert all(prime % factor for factor in range(2, isqrt(prime) + 1))
        assert pow(29, 768, prime) == 1
        targets = [26*pow(29, 227 + 256*j, prime) % prime for j in range(3)]
        excluded = set()
        for r in sorted({r for r, _ in remaining}):
            possible = set()
            for a in range(prime):
                f = 1 + r*a
                denominator, twice_trace = period_seven_values(a, a*f**2, a*f, a*f**3 + r)
                if denominator % prime:
                    possible.add(twice_trace % prime)
            excluded.update((r, j) for j in range(3) if targets[j] not in possible)
        counts.append(len(remaining & excluded))
        remaining -= excluded

    assert not remaining
    assert counts == [129, 45, 33, 9, 21, 6, 7, 4, 2, 1, 1]
    assert sum(counts) == 86*3
    print("Residue pairs excluded by prime:", dict(zip(SIEVE_PRIMES, counts)))


def short_period(m, t):
    """Return periodic digits and (P_i,Q_i) for nonsquare m of period at most 7."""
    shift, denominator, digit = 0, 1, t
    digits, states = [], []
    for _ in range(7):
        shift = digit*denominator - shift
        denominator = (m - shift**2)//denominator
        digit = (t + shift)//denominator
        digits.append(digit)
        states.append((shift, denominator))
        if digit == 2*t:
            return digits, states
    return [], []


def convergent(digits):
    numerator, prev_numerator = 1, 0
    denominator, prev_denominator = 0, 1
    for digit in digits:
        numerator, prev_numerator = digit*numerator + prev_numerator, numerator
        denominator, prev_denominator = digit*denominator + prev_denominator, denominator
    return numerator, denominator


def check_period_seven_row(m, t, digits, states, trace, denominator):
    """Check the central identities and, when applicable, the size bounds of the proof."""
    a, b, c = digits[:3]
    d = m - t*t
    r = 2*t - a*d
    remainder = a*d - b*(1 + a*r)
    e = d - b*r
    h = t - states[3][0]
    middle_denominator = e + b*remainder
    assert 0 < r < d and remainder >= 0 and e >= 1 and 0 <= h <= t
    assert a*e == b + remainder
    assert middle_denominator == states[2][1] == states[3][1]
    assert 2*t == a*b*r + b + remainder + r
    assert middle_denominator**2 == d + (2*t - h)*h
    assert c*middle_denominator == 2*t - remainder - h
    assert period_seven_values(a, b, c, 2*t) == (denominator, 2*trace)

    if 13**3*denominator**4 < trace**3:
        return False

    assert r*r*middle_denominator**2 <= K*t and r*r*h <= K
    if remainder > 0:
        assert r*remainder <= 3*K
        if b <= K*(1 + remainder + r):
            assert e <= K*(1 + remainder + r) + remainder
        else:
            assert e <= K*r*(1 + remainder)
    else:
        assert h > 0 and e**2 == e*(1 + r*a)*(1 + a*h) + h*(r - h)
        if h == r:
            assert e == (1 + r*a)**2
        else:
            assert e <= abs(h*(r - h))
    return True


def check_continued_fractions():
    counts = Counter()
    size_rows = 0
    for m in range(2, 150001):
        t = isqrt(m)
        if m == t*t:
            continue
        digits, states = short_period(m, t)
        period = len(digits)
        if period % 2 == 0:
            continue
        palindrome = digits[:-1]
        assert palindrome == palindrome[::-1]
        trace, denominator = convergent([t, *palindrome])
        assert trace**2 - m*denominator**2 == -1
        counts[period] += 1
        if period < 7:
            assert denominator <= 13*m
        else:
            size_rows += check_period_seven_row(m, t, digits, states, trace, denominator)

    assert counts == {1: 387, 3: 122, 5: 487, 7: 276} and size_rows == 71
    print("Odd periods through 150000:", dict(sorted(counts.items())))
    print("Period-seven rows meeting the size inequality:", size_rows)


if __name__ == "__main__":
    check_trace_bounds()
    check_residue_sieve()
    check_continued_fractions()
