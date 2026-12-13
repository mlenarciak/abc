#!/usr/bin/env python3
"""Independent finite tests for the two-node and distinct-node bounds.

No dependencies beyond Python 3. Do not use the interpreter's -O flag.
"""
from functools import lru_cache
from itertools import product
from math import comb, gcd


def add(u, v):
    return tuple(x+y for x, y in zip(u, v))


def mul(c, v):
    return tuple(c*x for x in v)


@lru_cache(maxsize=16384)
def shift(c, v):
    return tuple(sum(comb(c, i-j)*x if c >= 0 else
                     (-1)**(i-j)*comb(i-j-c-1, i-j)*x
                     for j, x in enumerate(v[:i+1])) for i in range(len(v)))


def bend(c, v):
    return add(shift(c,v), mul(-1,v))


def commutator_tests(s, p):
    Q = p**s
    powers = [p**(i+1) for i in range(s)]
    first = (1,) + (0,)*(s-1)
    basis = [mul(p, first)]
    for j in range(1, s):
        basis.append(bend(p, basis[-1]))
    for j, row in enumerate(basis):
        assert row[:j] == (0,)*j and row[j] == powers[j]
    assert basis[-1] == (0,)*(s-1)+(Q,)

    def reduce(v):
        for j, row in enumerate(basis):
            v = add(v, mul(-(v[j]//powers[j]), row))
        return v

    L = list(product(*(range(k) for k in powers)))
    assert p*len(L) == p**(1+s*(s+1)//2)
    for v in L:
        assert reduce(v) == v
        assert reduce(add(v, shift(-p, basis[0]))) == v
        if not any(v):
            continue
        j = next(i for i, t in enumerate(v) if t)
        w = v
        for k in range(s-1-j):
            w = bend(p, w)
        assert w == (0,)*(s-1)+(p**(s-1-j)*v[j],)
        assert (Q//p) % gcd(Q, w[-1]) == 0
    for z in range(1, p):
        w = basis[0]
        for k in range(s-1):
            w = bend(z, w)
        assert w == (0,)*(s-1)+(p*z**(s-1),)
        assert gcd(Q, w[-1]) == p
    return len(L)*p


def rank(rows, p):
    a = [r[:] for r in rows]
    m, n = len(rows), len(rows[0])
    i = 0
    for j in range(n):
        k = next((v for v in range(i,m) if a[v][j]),None)
        if k is None:
            continue
        a[i],a[k] = a[k],a[i]
        t = pow(a[i][j],-1,p)
        a[i] = [v*t%p for v in a[i]]
        for k in range(i+1,m):
            t = a[k][j]
            a[k] = [(v-t*w)%p for v,w in zip(a[k],a[i])]
        i += 1
        if i == m:
            break
    return i


def interpolation_tests(s, p):
    """Solve the first carry constraints directly.

    Unknown second slot f_1 has degree <= p, and the lift at each
    node may have its own free constant. Compare two ranks to decide
    consistency. The derivative obstruction is exact in this problem.
    """
    h = (p-1)//s
    rows = []
    m0 = (p-1)//h
    for x in range(m0+1):
        for k in range(1,h+1):
            row = [comb(i,k)*pow(x,i-k,p)%p if i>=k else 0 for i in range(p+1)]
            rhs = -(comb(p,k)//p)*pow(x,p-k,p)%p
            rows.append(row+[rhs])
        if x+1 in (m0,m0+1):
            consistent = rank(rows,p)==rank([r[:-1] for r in rows],p)
            assert consistent == ((x+1)*h <= p-1)
    for b in range(s+1):
        g = [max(0,s-b*(s-1-j)) for j in range(s)]
        assert all(g[j] <= g[i]+b*(j-i) for j in range(s) for i in range(j+1))
        D = b+sum(g)
        assert D >= 2*s and (D == 2*s) == (s==2 or 2*b>=s)
        assert b!=1 or D == 1+s*(s+1)//2
        for i in range(s):
            for j in range(s):
                z = sum(pow(u, (i-j)%(p-1), p**s) for u in
                        (pow(k, p**(s-1), p**s) for k in range(1,p)))
                assert z%(p**s) == (p-1)*(i==j)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    count = sum(commutator_tests(s,p) for s,p in
                ((2,2),(2,3),(3,2),(3,3),(4,2),(4,3),(3,5)))
    print("PASS", count, "coset representatives at seven integer parameter pairs")
    n = 0
    for p in (3,5,7,11,13,17,19,23,29,31,37,41):
        for s in range(2,min(p,10)):
            interpolation_tests(s,p)
            n += 1
    print("PASS", n, "Witt carry systems at the last consistent and first impossible node counts")


if __name__ == "__main__":
    main()
