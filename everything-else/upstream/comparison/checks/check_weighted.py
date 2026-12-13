#!/usr/bin/env python3
"""Finite checks for the two-cut calculations. Python standard library."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

P = 1009


def rank(rows):
    """Sparse Gaussian elimination of a matrix represented by (row, column, value)."""
    table = defaultdict(dict)
    for i, j, v in rows:
        table[i][j] = (table[i].get(j, 0) + v) % P
    pivots = {}
    for row in table.values():
        while row:
            j = min(row)
            if not row[j]:
                del row[j]
                continue
            if j not in pivots:
                inv = pow(row[j], -1, P)
                pivots[j] = {k: v*inv % P for k, v in row.items()}
                break
            c = row[j]
            for k, v in pivots[j].items():
                row[k] = (row.get(k, 0) - c*v) % P
    return len(pivots)


def epr(dim):
    a, b, c, d = dim
    return [((i, l), (i, j), (j, k), (k, l))
            for i, j, k, l in product(range(a), range(b), range(c), range(d))]


def cuts(tensor):
    h = rank(((a, l), (m, t), 1) for a, l, m, t in tensor)
    v = rank(((a, t), (l, m), 1) for a, l, m, t in tensor)
    return h, v


def cycles():
    count = 0
    for dims in product(range(1, 4), repeat=4):
        a, b, c, d = dims
        g = epr(dims)
        aux = epr((b, a, d, c))
        assert cuts(g) == (b*d, a*c)
        assert cuts(aux) == (a*c, b*d)
        rows = (((A, A1), (M, M1), 1)
                for A, L, M, T in g for A1, L1, M1, T1 in aux
                if L == L1[::-1] and T == T1[::-1])
        assert rank(rows) == prod(dims)
        count += 1
    return count


def tags():
    count = 0
    for m, d in product(range(1, 12), range(1, 20)):
        tag = [(i, y, (i, y), (i, y)) for i, y in product(range(m), range(d))]
        assert cuts(tag) == (m*d, m*d)
        aux = [(j, j, 0, 0) for j in range(m)]
        assert cuts(aux) == (1, m)
        rows = (((l, l1), (t, t1), 1)
                for a, l, _, t in tag for a1, l1, _, t1 in aux if a == a1)
        assert rank(rows) == m*d
        count += 1
    return count


def arc():
    """Compare x*p + y*q against the piecewise support by squaring twice."""
    count = 0
    for z, x, y in product(range(1, 10), range(9), range(9)):
        if not (x or y):
            continue
        alpha = Q(z, 10)
        eta = 1-alpha
        a = abs(alpha-eta)
        c0 = alpha**2+eta**2
        if x <= a*y:
            optimum = (a*x+y)**2
            c_star = Q(-1)
        elif y <= a*x:
            optimum = (x+a*y)**2
            c_star = Q(1)
        else:
            optimum = (1+a*a)*(x*x+y*y)
            c_star = c0*(x*x-y*y)/(2*alpha*eta*(x*x+y*y))
        assert -1 <= c_star <= 1
        for c in [Q(j, 15) for j in range(-15, 16)] + [c_star]:
            p2 = c0+2*alpha*eta*c
            q2 = c0-2*alpha*eta*c
            assert p2+q2 == 1+a**2
            assert a**2 <= p2 <= 1 and a**2 <= q2 <= 1
            ub = optimum - x*x*p2 - y*y*q2
            assert ub >= 0
            slack = ub**2-4*x*x*y*y*p2*q2
            assert slack >= 0 and (c != c_star or not slack)
            count += 1
    return count


def finite_terms():
    """Exact tenth powers check the term estimate from the finite-size proof."""
    count = 0
    for z, m0, n0 in product(range(1, 10), (1, 2, 4), (1, 2, 3, 5)):
        m, n = m0**10, n0**10
        c = Q(10-z, 10*n0**z)
        for v in (1, (n+1)//2, n):
            for h in (1, 2, m, m*v, max(1, m*v-1), m*v+1):
                u = min(Q(h, m), v)
                bound = (m0**z-c)*u+c*v
                assert bound**10 <= h**z*v**(10-z)
                count += 1
    return count


def decoder_v(m):
    """Exact vertical matrix per mask sector.

    A row is the test position i and the m binary probe coordinates,
    after replacing the tested coordinate by a fixed scalar. A column is
    the target position k and the other labels a in {1,2}. Once alpha,y
    are fixed every other variable contributes a nonzero column scalar.
    """
    base = (1, 0)
    probes = {1: (1, -2), 2: (1, -3)}
    ideal = actual = 0
    for sector in product(range(3), repeat=m):
        y, hit = [], []
        for k in range(m):
            for labels in product((1, 2), repeat=m-1):
                a = labels[:k] + (0,) + labels[k:]
                w = [base if not j else probes[j] for j in a]
                for i in range(m):
                    tested = (w[i][0]+w[i][1]*pow(sector[i]+1, -1, P)) % P
                    if not tested:
                        continue
                    for bits in product(range(2), repeat=m-1):
                        value = tested*prod(v[z] for v, z in
                                          zip(w[:i]+w[i+1:], bits))
                        if value % P:
                            entry = ((i, bits), (k, labels), value)
                            y.append(entry)
                            if i == k:
                                hit.append(entry)
        ideal += rank(hit)
        actual += rank(y)
    assert ideal == 3**m * m * 2**(m-1)
    assert actual == 3**m * (2**m-1)
    return actual, ideal


if __name__ == "__main__":
    print("cycle witnesses:", cycles())
    print("tag witnesses:", tags())
    print("support comparisons:", arc())
    print("finite scalar inequalities:", finite_terms())
    for length in (2, 3, 4, 5):
        print("vertical sector ranks / D^m, actual and ideal, m =", length, decoder_v(length))
    print("PASS")
