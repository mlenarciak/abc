#!/usr/bin/env python3
"""Exact tests for Counting large primitive triples with bounded radical.

These are finite examples of the local interpolation and gradient arguments.
The Hensel samples are solutions modulo p^k, with arbitrary-sized integer
lifts used for the determinant. Python 3 standard library.
"""
from math import comb, factorial, gcd


def det(matrix):
    """Fraction-free elimination."""
    rows = [list(r) for r in matrix]
    n = len(rows)
    previous = sign = 1
    for i in range(n-1):
        for j in range(i, n):
            if rows[j][i]:
                break
        else:
            return 0
        if j != i:
            rows[i], rows[j] = rows[j], rows[i]
            sign *= -1
        a = rows[i][i]
        for j in range(i+1, n):
            for h in range(i+1, n):
                x = a*rows[j][h] - rows[i][h]*rows[j][i]
                rows[j][h], rem = divmod(x, previous)
                assert rem == 0
            rows[j][i] = 0
        previous = a
    return sign*rows[-1][-1]


def val(x, p):
    assert x
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def mul(a, b, mod):
    return [sum(a[j]*b[i-j] for j in range(i+1)) % mod for i in range(len(a))]


def lift(x, p, k, r, t):
    """Lift r satisfying r^2+tr=x^9−x at a simple root."""
    f = lambda y: y*y+t*y-x**9+x
    assert f(r) % p == 0
    der_inv = pow(2*r+t, -1, p)
    for i in range(1, k):
        mod = p**i
        r += mod*((-f(r)//mod)*der_inv % p)
        assert f(r) % (p*mod) == 0
    return r


def interpolate(p, x0, root, linear, degree, k):
    # The low-degree constraint w=x^3 leaves two coordinates x,y.
    # Impose y^2+linear*y=w^3−x and eliminate w. The p=2 test uses
    # a linear term to keep the implicit Jacobian invertible.
    mod = p**k
    y0 = lift(x0, p, k, root, linear)
    inv = pow(2*y0+linear, -1, mod)
    y = [y0]
    for i in range(1, k):
        ci = comb(9,i)*x0**(9-i) if i <= 9 else 0
        ci -= int(i == 1)
        ci -= sum(y[j]*y[i-j] for j in range(1, i))
        y.append(ci*inv % mod)
    x = [x0, 1]+[0]*(k-2)
    powers = [(i, s-i) for s in range(degree+1) for i in range(s+1)]
    n = len(powers)
    assert n == comb(degree+2, 2) and 2*k <= n
    coefficients = []
    for i, j in powers:
        row = [1]+[0]*(k-1)
        for _ in range(i):
            row = mul(row, x, mod)
        for _ in range(j):
            row = mul(row, y, mod)
        coefficients.append(row)
    samples = []
    for j in range(n):
        X = x0+p*j
        Y = lift(X, p, k, root, linear)+mod*j**7
        W = X**3
        assert (Y*Y+linear*Y-W**3+X) % mod == 0
        V = [(X-x0)**h for h in range(k)]
        actual = [X**a*Y**b for a, b in powers]
        for v, c in zip(actual, coefficients):
            assert (v-sum(i*j for i, j in zip(c,V))) % mod == 0
        samples.append(actual)
    valuation = val(det(samples), p)
    assert valuation >= (n-k)*k
    print(f"p={p:2}, n={n:2}, k={k:2}, determinant valuation "
          f"{valuation} >= {(n-k)*k}")


def gradient():
    cases = sharp = 0
    for a in range(1, 81):
        for b in range(1, 81):
            if gcd(a, b) != 1:
                continue
            assert a*b+b*(-a) == 0
            for A in range(-8, 9):
                if A == 0:
                    continue
                for B in range(-8, 9):
                    if a*A+b*B == 0:
                        assert a <= abs(B) and b <= abs(A)
                        sharp += (abs(B) == a and abs(A) == b)
                    elif a+b > 2*max(abs(A), abs(B)):
                        cases += 1
    print(f"Large primitive gradient exclusions {cases}, equality witnesses {sharp}")


def vanishing():
    n, p, k = 6, 5, 3
    a = [1, -1, 2, 3, 0, -2]
    b = [-2, 1, 3, 2, 1, -1]
    M = [[x*y for y in b] for x in a]
    A = [x % (p**k) for x in a]
    C = [x % (p**k) for x in b]
    assert all((M[i][j]-A[i]*C[j]) % p**k == 0
               for i in range(n) for j in range(n))
    bound = max(abs(x) for row in M for x in row)
    assert factorial(n)*bound**n < p**((n-1)*k)
    assert det(M) == 0
    # Sharp rank loss with nonzero determinant.
    for r in range(n):
        B = [[(1 if i < r else p**k)*int(i == j) for j in range(n)]
             for i in range(n)]
        assert val(det(B), p) == (n-r)*k
    print("Strict vanishing criterion and 6 sharp local examples")


def verify_dimensions():
    cases = 0
    for n in range(2, 33):
        for s in range(2, n+1):
            for L in (1024*(n+1)**2+1, 10**7, 10**12):
                t = (256*n*n*L)**(s-1)
                N = comb(s+t, s)
                k, r = 16*t*L, (N+1)//2
                low = comb(s+k-2, s-1)
                assert t <= L**(2*n) and 4*low < N
                assert N.bit_length() <= t*L
                # log 2 > 1/2, log N <= t*L.
                assert k*(r-low) > 4*r*t*L
                # Round the coefficient box up and differentiate.
                assert 4+2*N.bit_length()+t*L+t*t.bit_length() <= L**(4*n)
                cases += 1
    print("Interpolation dimensions and coefficient heights", cases)


def check_minors():
    from itertools import product

    full = critical = 0
    for p in (2, 3, 5, 7, 11):
        for u, v in product(range(1, p), repeat=2):
            for a, b, c, d in product(range(p), repeat=4):
                first, second = (u*a+v*b) % p, (u*c+v*d) % p
                if (a*d-c*b) % p:
                    assert first or second
                    full += 1
                elif first and not second:
                    assert c == d == 0
                    critical += 1
    print("Full-rank and critical differential tests", full, critical)


def row_basis(rows):
    """Select a rational basis by fraction-free elimination."""
    pivots, basis = {}, []
    for row in rows:
        a = dict(row)
        while a:
            i = min(a)
            if i not in pivots:
                pivots[i] = a
                basis.append(row)
                break
            b = pivots[i]
            a = {j: b[i]*a.get(j, 0) - a[i]*b.get(j, 0) for j in a.keys() | b.keys()}
            a = {j: x for j, x in a.items() if x}
            if a:
                g = gcd(*a.values())
                a = {j: x//g for j, x in a.items()}
    return basis


def incidence():
    from collections import defaultdict

    cap = 175
    valuations = [{} for _ in range(cap+1)]
    for p in range(2, cap+1):
        if not valuations[p]:
            for n in range(p, cap+1, p):
                valuations[n][p] = val(n, p)

    def ratio(abc, omitted):
        a, b = [m for j, m in enumerate(abc) if j != omitted]
        return {**valuations[a], **{p: -e for p, e in valuations[b].items()}}

    groups = defaultdict(list)
    for c in range(2, cap+1):
        for a in range(1, c):
            if gcd(a, c) > 1:
                continue
            abc = (a, c-a, c)
            for i, x in enumerate(abc):
                for p, e in valuations[x].items():
                    if e >= 2:
                        b1, b2 = [m for j, m in enumerate(abc) if j != i]
                        assert (b1*b1-b2*b2) % (p**e) == 0
                        groups[p, i].append(abc)
    pairs = count = 0
    for (p, i), triples in groups.items():
        first = row_basis([ratio(t, i) for t in triples])
        support = {q for row in first for q in row}
        sub = defaultdict(list)
        for t in triples:
            assert set(ratio(t, i)) <= support
            # The other side need not have exponent >=2 on a tiny example.
            if t == (1, 1, 2):
                continue
            j = max((j for j in range(3) if j != i), key=lambda j: t[j])
            q = max(valuations[t[j]], key=valuations[t[j]].get)
            assert q != p and q in support
            sub[q, j].append(t)
        for (q, j), rows in sub.items():
            second = row_basis([ratio(t, j) for t in rows])
            paired = [{(h, l): e for h in (0, 1) for l, e in ratio(t, h).items()}
                      for t in rows]
            rank = len(row_basis(paired))
            assert rank <= len(first)+len(second)
            assert len(set(rows)) <= 2**(8*rank+8)
            pairs += 1
            count += len(rows)
    print("Prime classes, two-prime classes, incidences", len(groups), pairs, count)


if __name__ == "__main__":
    for p, x, root, linear in [(2,3,0,1), (11,2,2,0), (13,2,4,0), (19,2,4,0)]:
        interpolate(p, x, root, linear, 4, 7)
        interpolate(p, x, root, linear, 5, 10)
    vanishing()
    gradient()
    verify_dimensions()
    check_minors()
    incidence()
    print("PASS")
