#!/usr/bin/env python3
"""Exact order, Newton-sum and determinant controls for power divisors."""
from fractions import Fraction
from itertools import product
from math import gcd


def convolution(a, b, p):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] = (out[i+j]+x*y) % p
    return out


def allowed(j, r, theta):
    return j*theta <= r*(j//r)


def order_squeeze():
    checked = missing = equality = 0
    for r in range(2, 8):
        for degrees in ((1,), (1, 1), (1, 2), (4, 1, 2)):
            for d in range(r, 4*r+1):
                for m in product(range(d//r+1), repeat=len(degrees)):
                    ell = sum(degrees)
                    v = sum(w*a for w, a in zip(degrees, m))
                    if not v:
                        continue
                    theta = Fraction(r*v, ell*d)
                    rem = [d-r*a for a in m]
                    assert sum(w*a for w, a in zip(degrees, rem)) == ell*d-r*v
                    assert all(r*a+t == d for a, t in zip(m, rem))
                    for j in range(1, d+1):
                        needed = sum(w*max(0, a-j//r) for w, a in zip(degrees, m))
                        limit = (d-j)*Fraction(ell, r)*theta
                        if needed <= limit:
                            assert allowed(j, r, theta)
                        if not allowed(j, r, theta):
                            assert needed > limit
                            missing += 1
                        if j*theta == r*(j//r):
                            equality += 1
                        checked += 1
    print("order comparisons", checked, "excluded", missing, "boundaries", equality)


def trace_controls():
    # 2521 is prime and every r through 10 divides 2520.
    p = 2521
    assert all(p % q for q in range(2, 51))
    g = next(a for a in range(2, p) if all(pow(a, (p-1)//q, p) != 1 for q in (2, 3, 5, 7)))
    checks = vanishing = order_checks = 0
    for r in range(2, 11):
        zeta = pow(g, (p-1)//r, p)
        assert pow(zeta, r, p) == 1 and all(pow(zeta, i, p) != 1 for i in range(1, r))
        for t in (Fraction(3, 4), Fraction(2, 3), Fraction(r, r+1), Fraction(1)):
            for d in range(2, 31):
                c = [1]+[(j*j+13*d+j) % p if allowed(j, r, t) else 0
                         for j in range(1, d+1)]
                if not c[-1]:
                    continue
                # The reciprocal roots of c[0] + ... + c[d]*X^d are
                # eigenvalues of the companion of the reversed polynomial.
                rows = [[int(i == j) for j in range(d)] for i in range(d)]
                sums = [d]
                for n in range(1, 2*d+6):
                    col = [(-sum(c[d-j]*row[j] for j in range(d))) % p for row in rows]
                    rows = [row[1:]+[v] for row, v in zip(rows, col)]
                    h = sum(rows[i][i] for i in range(d)) % p
                    sums.append(h)
                    newton = sum(c[j]*sums[n-j] for j in range(min(n, d+1)))
                    assert (newton+(n*c[n] if n <= d else 0)) % p == 0
                    if not allowed(n, r, t):
                        assert h == 0
                        vanishing += 1
                    checks += 1
                # In the norm under X -> zeta X only powers of X^r occur.
                norm = [1]
                for k in range(r):
                    z = pow(zeta, k, p)
                    norm = convolution(norm, [x*pow(z, j, p) % p for j, x in enumerate(c)], p)
                assert norm[-1] and all(not x for j, x in enumerate(norm) if j % r)
                order_checks += 1
    print("finite field norms", order_checks, "Newton identities", checks,
          "forced zero traces", vanishing)


def exceptional_shifts():
    # F(Y,Z)=(Y Z+1)(Z+Y+2). The four linear resultants are exact and
    # yield a divisibility even at primes dividing a leading coefficient.
    checks = actual = weights = 0
    for base in (2, 3, 5, 29):
        for r in range(2, 6):
            exponents = {}
            for b in range(1, 200):
                x = base**b
                val = (b*x+1)*(x+b+2)
                p = 1
                for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
                    while val % (q**r) == 0:
                        p *= q
                        val //= q**r
                if p > 1:
                    exponents[b] = p
                    actual += 1
            for b, p in exponents.items():
                for c, u in exponents.items():
                    if b < c <= 2*b:
                        t = base**(c-b)
                        res = (b-c*t)*(b*(c+2)-t)*(1-(b+2)*c*t)*(c+2-(b+2)*t)
                        assert res % (gcd(p, u)**r) == 0
                        checks += 1
            # Deliberate common roots for (Z+1)(Z+base^shift).
            for shift in range(1, 5):
                hits = []
                for distance in range(1, 25):
                    if any(base**distance*x == y for x, y in product((1, base**shift), repeat=2)):
                        hits.append(distance)
                assert hits == [shift]
    for r, ell, den, d in product(range(2, 10), (1, 2, 5), range(1, 12), (1, 3, 11, 30, 101)):
        for num in range(1, den+1):
            t = Fraction(num, den)
            e = int(t*d)
            terms = [max(0, (e-j+r-1)//r) for j in range(d+1)]
            for j, a in enumerate(terms):
                assert a*r+j >= e and (not a or (a-1)*r+j < e)
            cost = ell*(sum(terms)+t*Fraction((d+1)*(d-2*e), 2*r))
            assert 0 <= cost-ell*t*(1-t)*d*d/(2*r) <= 3*ell*d
            weights += 1
    print("actual power divisors", actual, "resultant pairs", checks, "weight sums", weights)


if __name__ == "__main__":
    order_squeeze()
    trace_controls()
    exceptional_shifts()
