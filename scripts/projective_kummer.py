"""Exact controls for Paper 21, using only the Python standard library."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod


def log_interval(a):
    """Enclose log(a) by the odd-power series with a geometric tail."""
    z = (Fraction(a) - 1) / (Fraction(a) + 1)
    w = abs(z)
    total = sum(2 * z ** (2*j + 1) / (2*j + 1) for j in range(24))
    tail = 2 * w**49 / (49 * (1 - w*w))
    return total - tail, total + tail


def constant():
    # A test point for (3.12) in arXiv:2510.14167v1, no numerical optimization.
    t, a = Fraction(127, 100), Fraction(4736, 10000)
    lower = (t * log_interval(t)[0] - (t-a) * log_interval(t-a)[1]
             - a * log_interval(a)[1]) / (t + 1 - a)
    upper = Fraction(6736, 10000) * log_interval(2)[1]
    assert lower - upper > Fraction(4, 100000)


def prime(p):
    return p >= 2 and all(p % k for k in range(2, 1 + isqrt(p)))


def crt(pairs):
    a, n = 0, 1
    for p, r in pairs:
        assert gcd(n, p) == 1
        a += n * (((r-a) * pow(n, -1, p)) % p)
        n *= p
    assert 0 <= a < n
    return a, n


def norm(v):
    return sum(x*x for x in v)


def small_basis(sample, lines):
    # A vertical line is encoded by None. First impose all vertical
    # conditions on the first coordinate, then match the second by CRT.
    v = prod(p for p in sample if lines[p] is None)
    a, n = crt((p, v*lines[p]) for p in sample if lines[p] is not None)
    x, y = (v, a), (0, n)
    while True:
        if norm(x) > norm(y):
            x, y = y, x
        d = x[0]*y[0] + x[1]*y[1]
        if 2*abs(d) <= norm(x):
            break
        r = (2*d + norm(x)) // (2*norm(x))
        y = (y[0] - r*x[0], y[1] - r*x[1])
    assert abs(x[0]*y[1]-y[0]*x[1]) == prod(sample)
    assert 3 * norm(x)*norm(y) <= 4 * prod(sample)**2
    for p in sample:
        for i, j in [x, y]:
            assert (i if lines[p] is None else j - i*lines[p]) % p == 0
    return x, y


def matched(sample, lines):
    x, y = small_basis(sample, lines)
    # For each p, x+k*y misses for at most one k in this interval.
    for k in range(len(sample)+1):
        a, b = x[0] + k*y[0], x[1] + k*y[1]
        if gcd(a, b, prod(sample)) == 1:
            for p in sample:
                assert a % p or b % p
                assert (a if lines[p] is None else b-a*lines[p]) % p == 0
            return a, b
    raise AssertionError("all combinations missed")


def projective():
    pool = [p for p in range(43, 86) if prime(p)]
    all_samples = list(combinations(pool, 3))
    count = 0
    # Include collinear, nearly collinear, vertical and unrelated directions.
    for t in range(26):
        lines = {p: (None if i < t % 5 else (t**(i+1) + i*t) % p)
                 for i, p in enumerate(pool)}
        for sample in all_samples:
            matched(sample, lines)
            count += 1
    assert count == 3120
    print("PASS", count, "rank-two samples with nonzero reductions")


def kummer(bases, exponents, selected, period, support):
    # Bases are allowed to be rational and to share primes.
    for p in selected:
        assert prime(p) and period % (p-1) == 0 and period % p and support % p
    J = prod(selected)
    n1, n2 = exponents
    lines = {p: n2*pow(n1, -1, p) % p if n1 % p else None for p in selected}
    x, y = matched(selected, lines)
    A = [x*period, y*period]
    ratio = prod(base**a for base, a in zip(bases, A))
    if ratio < 1:
        A = [-a for a in A]
        ratio = 1 / ratio
    c, b = ratio.numerator, ratio.denominator
    e = c - b
    assert e > 0 and e % J == 0 and gcd(b, e) == 1
    g = gcd(J, n1, n2)
    j = J // g
    nr = [v//g for v in exponents]
    pairs = [(2*support, 1)]
    for p in selected:
        if j % p:
            continue
        i = next(i for i, a in enumerate(A) if a % p)
        pairs.append((p, -nr[i] * pow(b*A[i], -1, p)))
    m, modulus = crt(pairs)
    assert 0 < m <= modulus == 2*support*j
    assert gcd(m, j*c) == 1 and gcd(j*c, e*m) == j
    for n, a in zip(nr, A):
        value = n + b*m*a
        assert value % j == 0
        w = ((value//j) * pow(c, -1, e*m//j)) % (e*m//j)
        r = (value - j*c*w) // (e*m)
        assert 0 <= w < e*m//j and n == j*c*w + e*m*r - b*m*a
    return g, j, c.bit_length()


def main():
    constant()
    projective()
    # All p in this list have p-1 dividing a common period.
    primes = [p for p in range(3, 122)
              if prime(p) and 120 % (p-1) == 0 and gcd(p, 120*13*29*17) == 1]
    tests = []
    for b in [1, 25, 483, 739, 5603, 10**55+23]:
        for P in list(combinations(primes, 2))[:3]:
            tests.append(kummer([Fraction(13), Fraction(29)], (2, 2*b), P, 120, 13*29))
    for n in [(7, -21), (11, 33), (77, -77), (12, -55), (0, -13)]:
        tests.append(kummer([Fraction(26, 5), Fraction(54, 17)], n,
                            (7, 11), 120, 2*3*5*13*17))
    assert {g for g, j, _ in tests} == {1, 7, 11, 77}
    print("PASS exact logarithmic margin > 0.00004, inputs", len(tests),
          "largest c in bits", max(z for _, _, z in tests))


if __name__ == "__main__":
    main()
