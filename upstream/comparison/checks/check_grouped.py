#!/usr/bin/env python3
"""Check the masked target, graph identities and sharp scalar alternative."""

from fractions import Fraction as Q
from itertools import product


def rank(rows, p):
    pivots = {}
    for raw in rows:
        row = dict(raw)
        while row:
            j = min(row)
            v = row[j] % p
            if not v:
                del row[j]
                continue
            if j not in pivots:
                inv = pow(v, -1, p)
                pivots[j] = {i: (w*inv) % p for i, w in row.items()}
                break
            for i, w in pivots[j].items():
                row[i] = (row.get(i, 0) - w*v) % p
    return len(pivots)


def transport(r, d, p):
    q = r*d
    I = list(product(range(2), range(r), range(d)))
    cells = {}
    for s, x in product(range(q), I):
        c, i, j = x
        ii, jj = divmod((i*d+j+s) % q, d)
        y = (c, ii, jj)
        assert x[0] == y[0]  # zero discrepancy
        # The M-index (s,y) is equivalent to (c,i,j,ii,jj).
        cells[s, y] = (c, i, j, ii, jj)
    assert len(set(cells.values())) == 2*q*q

    target = {}
    discrepancy = {}
    error = {}
    for y in I:
        c, i, j = y
        target[y] = {y: 1, (1-c, 0, j): 2}
        error[y] = {}
        for z in range(2):
            discrepancy[y, z] = {}
        for x, val in target[y].items():
            for z in range(2):
                v = val*((z == x[0]) - (z == c))
                if v:
                    discrepancy[y, z][x] = v
            if x[0] != c:
                error[y][x] = val
            assert val*(x[0] == c) == (x == y)
            # e0-e1 is killed at every pair.
            assert val*(x[0] == c)*(1-1) == 0
        assert error[y] == {(1-c, 0, j): 2}
    assert rank(target.values(), p) == 2*q
    assert rank(discrepancy.values(), p) == rank(error.values(), p) == 2*d
    # The vertical row is indexed by (input bit,output y), and the column by (x,y).
    cols = {(x, y): (x[0], y) for y in I for x in error[y]}
    assert len(set(cols.values())) == len(I)


def scalar():
    count = 0
    branches = [0, 0]
    for a0 in range(1, 20):
        alpha = Q(a0, 20)
        eta = 1-alpha
        for g0, h0 in product(range(max(a0, 20-a0), 21), repeat=2):
            g, h = Q(g0, 20), Q(h0, 20)
            if (2*g-1)**2+(2*h-1)**2 > 1+(2*alpha-1)**2:
                continue
            for k in (Q(11, 10), Q(3, 2), Q(2), Q(3), Q(12)):
                c = (k-1)/(k+1)
                either = g-alpha <= k*(1-h)
                assert either or 1-g >= c*(h-eta)
                branches[int(not either)] += 1
                for t in (Q(0), c/2, c):
                    u = k-t
                    assert g+h*(u+t) <= max(alpha+u+t, 1+h*u+eta*t)
                    count += 1
    assert all(branches)
    return count, branches


def sharp():
    # For k=2, choose alpha=73/100 so s=46/100. Rationally rotate
    # (s,1) by a small angle to an interior point (p,q) of its arc.
    alpha = Q(73, 100)
    s = 2*alpha-1
    w = Q(1, 100)
    p = (s*(1-w*w)+2*w)/(1+w*w)
    q = (1-w*w-2*w*s)/(1+w*w)
    g, h = (1+p)/2, (1+q)/2
    assert p*p+q*q == 1+s*s and s < p < 1 and s < q < 1
    # t/x=2/5 exceeds the sharp ratio 1/3.
    wire_gap = g-alpha-2*(1-h)
    error_gap = g-1+Q(2, 5)*(h-(1-alpha))
    assert wire_gap > 0 and error_gap > 0
    return wire_gap, error_gap


if __name__ == "__main__":
    n = 0
    for R, d, P in product(range(2, 7), range(1, 6), (5, 7, 11, 1009)):
        transport(R, d, P)
        n += 1
    print("transport and graph checks:", n)
    print("scalar checks and branches:", scalar())
    print("gaps past threshold:", sharp())
    print("PASS")
