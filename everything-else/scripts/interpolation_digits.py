#!/usr/bin/env python3
"""Exact finite controls for Note 108. Only the Python standard library is needed."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from random import Random


# Sparse polynomials in X,Y,W,Z and the Laurent parameter t.
ZERO = (0, 0, 0, 0, 0)
ONE = {ZERO: 1}


def term(i, coeff=1, exponent=1):
    return {tuple(exponent if j == i else 0 for j in range(5)): coeff}


def add(*polys):
    out = defaultdict(int)
    for p in polys:
        for m, c in p.items():
            out[m] += c
    return {m: c for m, c in out.items() if c}


def scale(p, c):
    return {m: v*c for m, v in p.items() if v*c}


def mul(p, q):
    out = defaultdict(int)
    for m, c in p.items():
        for n, d in q.items():
            out[tuple(i+j for i, j in zip(m, n))] += c*d
    return {m: c for m, c in out.items() if c}


def power(p, e):
    out = ONE
    for _ in range(e):
        out = mul(out, p)
    return out


def direction(p, row):
    out = defaultdict(int)
    for m, c in p.items():
        for j, r in enumerate(row):
            if r and m[j]:
                n = m[:j] + (m[j]-1,) + m[j+1:]
                out[n] += c*r*m[j]
    return {n: v for n, v in out.items() if v}


def tangent(r, s, a, b):
    # The first two coordinates are u/t² and v/t² at u=r², v=s².
    # After scaling by t², their two tangent rows are
    # (1,0,A*t^(2-a)), (0,1,B*t^(2-b)). Normalize at the largest minor.
    A = Q(a, 2) * Q(r)**(a-2)
    B = Q(b, 2) * Q(s)**(b-2)
    if max(a, b) <= 2:
        return (1, 0, A if a == 2 else 0), (0, 1, B if b == 2 else 0)
    if a >= b:
        return (0, 0, 1), (-B/A if a == b else 0, 1, 0)
    return (1, 0, 0), (0, 0, 1)


def degeneration():
    count = 0
    for a, b, (r, s) in product(range(1, 6), range(1, 6), [(1, 2), (3, 1)]):
        X = add(term(0), term(4, r*r, -2))
        Y = add(term(1), term(4, s*s, -2))
        W = add(term(2), term(4, r**a, -a), term(4, s**b, -b))
        # The last translated additive coordinate uses a half-integral
        # power of the first or second one when a or b is odd.
        A, B = power(X, a), power(Y, b)
        P = add(power(add(power(W, 2), scale(A, -1), scale(B, -1)), 2),
                scale(mul(A, B), -4))
        H = power(add(X, Y), 2)
        Z = term(3)
        E = (r*r+s*s)**2
        # Two multiplicative arcs, one with a pole and one with a zero.
        G = add(mul(Z, term(4, E, -4)), scale(H, -1))
        J = add(mul(mul(Z, term(4, Q(1, E), 4)), H), scale(ONE, -1))
        v, w = tangent(r, s, a, b)
        assert any(v[i]*w[j] != w[i]*v[j] for i, j in [(0, 1), (0, 2), (1, 2)])
        for F in (P, G, J, mul(P, G), mul(P, J)):
            low = min(m[-1] for m in F)
            limit = {m[:-1]+(0,): c for m, c in F.items() if m[-1] == low}
            assert limit and sum(c for m, c in limit.items() if m[:3] == ZERO[:3]) == 0
            assert not direction(limit, v) and not direction(limit, w)
            count += 1
    return count


def interpolation():
    # A nonzero determinant modulo p certifies a nonzero rational determinant.
    p = 1000003
    count = 0
    for degree, terms, base in product(range(5), range(1, 7), (1, 2, 3, 7)):
        bases = sorted({pow(base, j, p) for j in range(terms)})
        cols = [(a, d) for a in bases for d in range(degree+1)]
        m = len(cols)
        for start in (-m-2, -(m//2), 1):
            mat = [[pow(a, i, p)*pow(i, d, p) % p for a, d in cols]
                   for i in range(start, start+m)]
            for j in range(m):
                r = next(i for i in range(j, m) if mat[i][j])
                mat[j], mat[r] = mat[r], mat[j]
                inv = pow(mat[j][j], -1, p)
                for i in range(j+1, m):
                    factor = mat[i][j]*inv % p
                    mat[i] = [(a-factor*b) % p for a, b in zip(mat[i], mat[j])]
            count += 1
    return count


def deletion():
    # Here t is a fourth additive variable. Delete Y and merge with W.
    rng = Random(5019)
    count = 0
    for c, d in product(range(-2, 3), repeat=2):
        A = add(term(2), term(1, c))
        B = add(term(4), term(1, d))
        for _ in range(10):
            F = term(0)
            for _ in range(5):
                m, n = rng.randrange(5), rng.randrange(5)
                F = add(F, mul(mul(power(A, m), power(B, n)),
                               term(3, rng.choice([-3, -1, 1, 2]), rng.randrange(5))))
            # The removed direction e_1 is dependent modulo invariants.
            assert not direction(F, (0, 1, -c, 0, -d))
            j = rng.choice(sorted({m[3] for m in F}))
            coeff = {m[:3]+(0, m[4]): v for m, v in F.items() if m[3] == j}
            for G in (F, coeff):
                order = 0
                while (D := direction(G, (0, 1, -1))):
                    G = D
                    order += 1
                assert order <= 8
                assert not direction(G, (0, 1, -c, 0, -d))
                merged = {m: v for m, v in G.items() if m[1] == 0}
                unmerged = {}
                for (x, _, w, z, t), v in merged.items():
                    H = mul({(x, 0, 0, z, t): v}, power(add(term(1), term(2)), w))
                    unmerged = add(unmerged, H)
                assert merged and unmerged == G
                count += 1
    return count


if __name__ == "__main__":
    print(f"PASS {degeneration()} translated polynomial limits and tangent directions")
    print(f"PASS {interpolation()} exponential interpolation determinants")
    print(f"PASS {deletion()} highest directional derivatives and coordinate merges")
