#!/usr/bin/env python3
"""Integer phase construction in Paper 22. All inequalities below are exact."""
from fractions import Fraction as F
from itertools import product
from random import Random


def short_return(N, e, w, limit=None):
    D = sum(t*x for t, x in zip(w, e))
    assert D
    m = N * (N**4+1)
    M = m * abs(D)
    width = M // N
    seen = {}
    for i in range(min(limit or m, N**len(e)+1)):
        z = tuple((i*x) % M for x in e)
        cell = tuple(x // width for x in z)
        if cell in seen:
            j, z0 = seen[cell]
            a = i-j
            u = tuple(x-y for x, y in zip(z, z0))
            value = sum(t*x for t, x in zip(w, u))
            assert abs(value) >= abs(D)
            assert all(abs(x) < width for x in u)
            assert all((a*x-y) % M == 0 for x, y in zip(e, u))
            return F(a if value > 0 else -a, M), m
        seen[cell] = i, z
    raise AssertionError("no return")


def shifted(N, E, C, B, limit=None):
    assert 1 <= len(C) <= 2 and 1 <= len(B) <= 2
    w = (len(B),)*len(C) + (-len(C),)*len(B)
    e = C+B
    if sum(t*x for t, x in zip(w, e)) == 0:
        return 0
    a, m = short_return(N, e, w, limit)
    eta = F(4, N)
    lam = (a+eta/(2*E)) % 1
    x = [(lam*n) % 1 for n in e]
    assert all(0 < h < eta for h in x)
    gain = sum(t*h for t, h in zip(w, x))/(len(B)*len(C))
    assert gain >= F(1, 8*m)
    cost = sum((-lam*n) % 1 for n in C)/len(C) + sum((lam*n) % 1 for n in B)/len(B)
    assert cost == 1-gain
    return 1


def main():
    E = 10**32+67
    groups = [(x,) for x in range(E-2, E+3)]
    groups += list(product(range(E-2, E+3), repeat=2))
    hits = sum(shifted(8, E, C, B) for C, B in product(groups, repeat=2))
    rng = Random(31)
    for _ in range(75):
        v = tuple(E+rng.randrange(-10**10, 10**10) for _ in range(4))
        hits += shifted(16, E, v[:2], v[2:])
    # Simulate the paper's actual eta without enumerating the entire grid.
    N = 4000
    E = 2*N*(N**4+1)*10**50
    for C, B in [((E+1,), (E,)), ((E,), (E+1,)),
                 ((E-2, E+1), (E, E)), ((E+2,), (E-1, E+1))]:
        hits += shifted(N, E, C, B, 10)
    assert hits > 750
    assert F(1, 4)-F(1, 100)-F(24, 999) > F(215, 1000)
    print(f"PASS {hits} unequal means, both signs, four tests at N=4000")


if __name__ == "__main__":
    main()
