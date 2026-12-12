#!/usr/bin/env python3
"""Independent exact tests for FractionalInterpolation.lean and its determinant profile."""
from fractions import Fraction
from math import comb, expm1
from random import Random


def simplex(r, D):
    if r == 0:
        yield ()
    else:
        for i in range(D+1):
            for y in simplex(r-1, D-i):
                yield (i,) + y


def zbinom(n, b):
    return comb(n, b) if n >= 0 else (-1)**b * comb(b-1-n, b)


def labels(r, a, delta):
    g = [0]
    for _ in range(r):
        g.append(g[-1] + a + int(delta*g[-1]))
    return g


def dimensions(g, a, delta, L):
    r, M = len(g)-1, g[-1]
    # The compressed expansion actually fits these slightly smaller caps.
    U = a*(L-1) + sum(g[:-1]) + M
    K = int((1+delta)*(L-1)) + r
    return U, K


class Rank:
    """Sparse modular Gaussian elimination; every accepted pivot increases rank by one."""
    def __init__(self, p):
        self.p = p
        self.basis = {}

    def add(self, row):
        p = self.p
        row = {i: x % p for i, x in enumerate(row) if x % p}
        while row:
            k = min(row)
            if k not in self.basis:
                c = pow(row[k], -1, p)
                self.basis[k] = {i: x*c % p for i, x in row.items()}
                return
            pivot = self.basis[k]
            c = row[k]
            for i, x in pivot.items():
                a = (row.get(i, 0) - c*x) % p
                if a:
                    row[i] = a
                else:
                    row.pop(i, None)


def quotient(r, a, delta, L, primes):
    g = labels(r, a, delta)
    M = g[-1]
    U, K = dimensions(g, a, delta, L)
    # Block j of the quotient has basis u^j (u^M-1)^e prod(u^g_i Y_i-1)^nu_i.
    basis = list(simplex(r+1, L-1))
    assert len(basis) == comb(L+r, r+1)
    groups = {(p, j): Rank(p) for p in primes for j in range(M)}
    remaining = set(groups)
    for y in simplex(r, K):
        shift = sum(s*t for s, t in zip(g, y))
        yparts = [1] * len(basis)
        for i, b in enumerate(basis):
            for e, h in zip(y, b[1:]):
                yparts[i] *= comb(e, h)
        for k in range(U):
            t, j = divmod(k-shift, M)
            todo = [p for p in primes if (p, j) in remaining]
            if not todo:
                continue
            row = [zbinom(t, b[0])*w for w, b in zip(yparts, basis)]
            for p in todo:
                R = groups[p, j]
                R.add(row)
                if len(R.basis) == len(basis):
                    remaining.remove((p, j))
            if not remaining:
                print(f"quotient g={g} L={L} rank={M*len(basis)} fields={primes}")
                return M*len(primes)
    raise AssertionError((g, L, remaining))


def rational_grid(r, a, delta, D, q, seed):
    rng = Random(seed)
    g = labels(r, a, delta)
    M = g[-1]
    v = [k + M*rng.randint(-2*q, 2*q) for k in g[:-1]]
    U, K = dimensions(g, a, delta, D+q-1)
    basis = [(e, nu) for e in range((D-1)//q+1) for nu in simplex(r, D-1-q*e)]
    R = Rank(65519)
    for y in simplex(r, K):
        b = sum(c*t for c, t in zip(v, y))
        for x in range(-(b//(M*q)), (U-1-b)//(M*q)+1):
            assert 0 <= M*q*x+b < U
            row = []
            for e, nu in basis:
                z = zbinom(x, e)
                for yi, ni in zip(y, nu):
                    z *= comb(yi, ni)
                row.append(z)
            R.add(row)
            if len(R.basis) == len(basis):
                print(f"weighted q={q} M={M} D={D} v={v} rank={len(basis)}")
                return
    raise AssertionError((g, v, q, D, len(R.basis), len(basis)))


def exponents():
    # Elementary asymptotic ratios use variable delta=x/r and a=r.
    for x in [0, Fraction(1,2), 1, 2, 4]:
        target = float(x)/expm1(float(x)) if x else 1
        for r in [16, 64, 256, 1024, 4096]:
            delta = Fraction(x, r)
            g = labels(r, r, delta)
            if x:
                # The finite geometric bound is checked separately on moderate r.
                if r <= 256:
                    s = ((1+delta)**r-1)/delta
                    assert (r-1)*s <= g[-1] <= r*s
            else:
                assert g[-1] == r*r
            ratio = r*r/g[-1]
        assert abs(ratio-target) < 0.001
        print(f"x={x} r={r} r²/M={ratio:.7f} target={target:.7f}")
    # x/(exp(x)-1) is tangent to 1-x/2 at zero and lies above it.
    for j in range(1, 101):
        x = j/100
        assert x/expm1(x) >= 1-x/2
        if j == 1:
            assert .49*x + x/expm1(x) < 1


def main():
    F = Fraction
    trials = [
        (2,1,F(0),4), (2,2,F(1,2),4), (3,1,F(1,2),4),
        (3,1,F(1),3), (3,2,F(2,3),3), (4,1,F(1,3),3), (4,2,F(1,2),3)
    ]
    blocks = sum(quotient(*s, [2,3,5,7,65519]) for s in trials)
    for seed, row in enumerate([
        (2,2,F(1,2),6,2), (2,3,F(1,3),7,3), (3,1,F(1,2),5,2),
        (3,2,F(1,2),5,3), (3,2,F(1),6,5), (4,1,F(1,3),4,2)
    ]):
        rational_grid(*row, seed)
    exponents()
    print(f"PASS: {blocks} quotient blocks, 6 rational grids, asymptotic checks")


if __name__ == "__main__":
    main()
