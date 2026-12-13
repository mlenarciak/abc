#!/usr/bin/env python3
"""Exact controls for local divisibility, simultaneous interpolation and averaging."""
from fractions import Fraction
from math import gcd, isqrt, lcm, prod

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
CURVES = ((0, -2, 3, 5), (-1, 1, 0, 1))


def plus(a, point, other):
    if point is None:
        return other
    if other is None:
        return point
    x, y = point
    u, v = other
    if x == u and y == -v:
        return None
    slope = (y-v)/(x-u) if x != u else (3*x*x+a)/(2*y)
    z = slope*slope-x-u
    return z, slope*(x-z)-y


def multiples(curve, scale, limit):
    a, b, x, y = curve
    a, b = a*scale**4, b*scale**6
    point = Fraction(x*scale**2), Fraction(y*scale**3)
    seq = [None]
    for _ in range(limit):
        result = plus(a, point, seq[-1])
        assert result is not None
        x, y = result
        assert y*y == x**3+a*x+b
        assert isqrt(x.denominator)**2 == x.denominator
        seq.append(result)
    return a, b, seq


def den(seq, idx):
    return isqrt(seq[abs(idx)][0].denominator) if idx else 0


def ordq(x, q):
    assert x
    e = 0
    while x % q == 0:
        x //= q
        e += 1
    return e


def local_test():
    tested = set()
    count = divisibilities = 0
    for curve in CURVES:
        for scale in (1, 2, 3, 6, 12):
            a, b, seq = multiples(curve, scale, 98)
            for i in range(1, 80):
                for j in range(1, 80):
                    assert gcd(den(seq, i), den(seq, j)) == den(seq, gcd(i, j))
                    divisibilities += 1
                for q in PRIMES:
                    w = ordq(den(seq, i), q)
                    if not w:
                        continue
                    bad = (4*a**3+27*b**2) % q == 0 or q == 2
                    tested.add((q, scale, bad))
                    for j in range(1, 19):
                        x, y = seq[j][0], seq[j+i][0]
                        det = x.numerator*y.denominator-x.denominator*y.numerator
                        assert det % q**w == 0
                        count += 1
    assert {(2, 12, True), (3, 12, True)} <= tested
    print("strong divisibility", divisibilities, "projective translations", count)

def coords(seq, idx):
    if not idx:
        return (1, 0)
    x = seq[abs(idx)][0]
    return (x.numerator, x.denominator)


def rows(data, indices, degree):
    factors = []
    for seq, idx in zip(data, indices):
        u, v = coords(seq, idx)
        factors.append([u**j*v**(degree-j) for j in range(degree+1)])
    return [a*b for a in factors[0] for b in factors[1]]


def kernel(matrix):
    """Clear denominators in a rational dependence after integer row reductions."""
    a = [row[:] for row in matrix]
    cols = len(a[0])
    pivots = []
    for j in range(cols):
        i = len(pivots)
        k = next((r for r in range(i, len(a)) if a[r][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        pivots.append(j)
        for t in range(i+1, len(a)):
            if a[t][j]:
                b = [a[i][j]*x-a[t][j]*y for x, y in zip(a[t], a[i])]
                g = gcd(*b)
                a[t] = [v//g for v in b] if g else b
    free = next(j for j in range(cols) if j not in pivots)
    coeff = [Fraction(int(j == free)) for j in range(cols)]
    for i, j in reversed(list(enumerate(pivots))):
        coeff[j] = -sum(c*x for c, x in zip(coeff, a[i]))/a[i][j]
    g = lcm(*(c.denominator for c in coeff))
    out = [int(g*c) for c in coeff]
    assert any(out)
    assert all(sum(x*y for x, y in zip(row, out)) == 0 for row in matrix)
    return out


def first_levels(g):
    """Check all levels, without factoring the elliptic denominators."""
    new = [1]
    so_far = 1
    for n in range(1, len(g)):
        new.append(g[n]//gcd(g[n], so_far))
        so_far = lcm(so_far, g[n])
        assert prod(new[a] for a in range(1, n+1) if n % a == 0) == g[n]
    y = len(g)-1
    assert prod(new[a]**(y//a) for a in range(1, y+1)) == prod(g[1:])
    assert all(y <= 2*(y//a)*a for a in range(1, y+1))


def simultaneous_test():
    visits = nonzero = powers = zeros = through_origin = inputs = tests = 0
    for scale, steps in ((1, (1, 1)), (1, (2, -1)), (6, (1, 1)), (1, (1, 2))):
        data = [multiples(curve, scale, 82)[-1] for curve in CURVES]

        def at(t, shifts):
            return tuple(s*t+a for s, a in zip(steps, shifts))

        def common(pair):
            return gcd(*(den(seq, i) for seq, i in zip(data, pair)))

        ranks = [common(at(t, (0, 0))) for t in range(41)]
        first_levels(ranks)
        for m0 in (2, 4, 6, 9, 12):
            old = lcm(*ranks[1:m0+1])
            degree = isqrt(4*m0-1)+1
            matrix = [rows(data, at(m, (0, 0)), degree) for m in range(1, m0+1)]
            coeff = kernel(matrix)
            inputs += len(matrix)
            for shifts in ((0, 0), (3, -1), (-5, -12), (-7, 2), (-2, -6)):
                for r in range(-14, 23):
                    pair = at(r, shifts)
                    row = rows(data, pair, degree)
                    w = abs(sum(x*c for x, c in zip(row, coeff)))
                    premium = 1
                    for m in range(1, m0+1):
                        target = at(r+m, shifts)
                        g = common(target)
                        if not g:
                            assert target == (0, 0)
                            continue
                        assert w % g == 0
                        high = g//gcd(g, old)
                        premium *= high
                        through_origin += int(0 in target)
                        visits += 1
                        if high > 1:
                            powers += 1
                        for seq, i, s in zip(data, pair, steps):
                            a, b = coords(seq, i)
                            u, v = coords(seq, m*s)
                            assert (a*v-b*u) % g == 0
                    # At a single nonzero evaluation all long-return levels
                    # divide the same integer, even when shorter levels recur.
                    if w:
                        assert w % premium == 0
                        nonzero += int(premium > 1)
                    else:
                        zeros += 1
                    tests += 1
    assert nonzero and through_origin and zeros
    print("interpolation rows", inputs, "evaluations", tests, "zeros", zeros)
    print("visits", visits, "with a pole", through_origin,
          "with long levels", powers, "nontrivial products at nonzeros", nonzero)


def gap_test():
    """Exhaust small zero sets and check the per-factor block count."""
    checked = 0
    for mask in range(1 << 10):
        z = [i for i in range(10) if mask >> i & 1]
        for width in range(1, 11):
            for bad in (set(), {1}, {2}, {1, 4}, {1, 2, 3}, set(range(1, 17))):
                cost = sum(1 for x in z for y in z if 0 < y-x <= width and y-x not in bad)
                assert len(z) <= (len(bad)+1)*((10+width-1)//width)+cost
                checked += 1
    print("block and exception tests", checked)


def quartic_test():
    # Check (17) directly on odd orbit points. Seeds include 3-divisible
    # entries, since coprimality with 3 is not needed for this identity.
    comparisons = 0
    for r in range(3, 18, 2):
        for s in range(1, r, 2):
            if gcd(r, s) != 1:
                continue
            d = r**4+s**4
            h = 1
            q = 2
            while q*q <= d:
                while d % (q*q) == 0:
                    d //= q*q
                    h *= q
                q += 1
            curve = (d*d, 0, Fraction(d*r*r, s*s), Fraction(d*d*r*h, s**3))
            seq = multiples(curve, 1, 28)[2]
            for n in (1, 3, 5, 7):
                x = seq[n][0]/d
                u, v = isqrt(x.numerator), isqrt(x.denominator)
                assert x == Fraction(u*u, v*v)
                u, v = max(u, v), min(u, v)
                f = u**4+v**4
                k = isqrt(f//d)
                assert d*k*k == f and u % 2 == v % 2 == 1
                a = u**4-v**4
                m = 4*u*u*v*v*f
                t = u**8+6*u**4*v**4+v**8
                assert a**4+m*m == t*t
                assert seq[2*n][0] == Fraction(d*a*a, m)
                assert seq[4*n][0] == Fraction(a**4-m*m, 4*u*v*a*k*t)**2
                b = u*v*(u*u-v*v)//4
                assert 4*den(seq, 4*n) == b*k*(u*u+v*v)*t
                assert den(seq, 4*n) % (b*k) == 0
                comparisons += 1
    print("quartic transfer", comparisons)


if __name__ == "__main__":
    local_test()
    simultaneous_test()
    gap_test()
    quartic_test()
