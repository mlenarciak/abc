#!/usr/bin/env python3
"""Finite arithmetic controls for the generalized Fermat base bound.

All assertions use integer or rational arithmetic. Decimal output is for
display only. Python 3 standard library.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, floor, gcd, lcm, prod


def vectors(d, s):
    if d == 1:
        yield (s,)
    else:
        for i in range(s + 1):
            for r in vectors(d - 1, s - i):
                yield (i,) + r


def multinomial(y, t):
    return prod(comb(a, b) for a, b in zip(y, t))


def unit_inverse(A):
    """Gauss-Jordan with integral pivots. A is a list of rows."""
    n = len(A)
    B = [v[:] + [int(i == j) for j in range(n)] for i, v in enumerate(A)]
    for k in range(n):
        assert B[k][k] == 1
        for i in range(n):
            if k != i and B[i][k]:
                b = B[i][k]
                B[i] = [v-b*w for v, w in zip(B[i], B[k])]
    assert all(B[i][:n] == [int(i == j) for j in range(n)] for i in range(n))
    return [v[n:] for v in B]


def inverse_test():
    rows = samples = missing = 0
    for q, D, K, d, M in [(2, 6, 8, 2, 5), (3, 9, 12, 2, 4),
                            (2, 8, 11, 1, 3), (2, 6, 9, 3, 5),
                            (3, 6, 8, 2, 4), (5, 10, 14, 1, 3)]:
        L = M+d
        shifts = [(3*i-2)*L-(M+i) for i in range(d)]
        cap = D//q
        idx = []
        for a in range(cap):
            bound = min(D-q*a-1, K-ceil(F(q*L*(a+1), M)))
            for s in range(bound+1):
                idx.extend((a, y) for y in vectors(d, s))
            missing += max(0, D-q*a-1-bound)
        n = len(idx)
        assert n
        pos = {p: i for i, p in enumerate(idx)}
        n0 = {}
        for a, y in idx:
            v = sum(t*h for t, h in zip(y, shifts))
            x0 = ceil(F(-v, L*q))
            j = L*q*(x0+a)+v
            assert 0 <= j <= M*(K-sum(y))
            n0[y] = x0+3*K
            assert 0 <= n0[y] <= n0[y]+a <= 6*K
        # The column operation of taking forward differences.
        raw = [[comb(n0[y]+u, a)*multinomial(y, mu) for u, y in idx]
               for a, mu in idx]
        A = [[sum((-1)**(u-i)*comb(u, i)*row[pos[i, y]] for i in range(u+1))
              for u, y in idx] for row in raw]
        assert A == [[comb(n0[y], a-u)*multinomial(y, mu) if u <= a else 0
                      for u, y in idx] for a, mu in idx]
        inv = unit_inverse(A)
        rows += n
        for j, (u, y) in enumerate(idx):
            for i, (a, mu) in enumerate(idx):
                # Vertical gaps telescope and horizontal gaps never decrease.
                if u < a or not multinomial(mu, y):
                    assert inv[j][i] == 0
                else:
                    bound = (2**(cap+1)*(6*K)**(u-a)*multinomial(mu, y)
                             *(2*cap+1)**(sum(mu)-sum(y)))
                    assert abs(inv[j][i]) <= bound
                samples += 1
        # A remaining row supported on y >= nu only sees paths of
        # length at most K-|nu| after starting the Schur elimination.
        for _, nu in idx:
            out = [sum(abs(inv[j][i]) for j, (_, y) in enumerate(idx)
                       if multinomial(y, nu)) for i in range(n)]
            for val, (_, mu) in zip(out, idx):
                if not multinomial(mu, nu):
                    assert val == 0
                else:
                    bound = (n*2**(cap+1+K)*(6*K)**cap
                             *(2*cap+1)**(sum(mu)-sum(nu)))
                    assert val <= bound
    assert missing > 0
    print(f"Unit blocks 6, rows {rows}, exact inverse entries {samples}")


def val(x, p):
    def order(n):
        k = 0
        while n % p == 0:
            k += 1
            n //= p
        return k
    assert x
    x = F(x)
    return order(x.numerator)-order(x.denominator)


def exponents():
    for a, b, e in product(range(1, 45), repeat=3):
        assert a*b*e <= gcd(a, b, e)*lcm(a, b)*lcm(a, e)
    cases = 0
    for entry in [((3, 2), (2, 4), (5, 2)), ((2, 5), (7, 2), (3, 4)),
                  ((1, 7), (2, 3), (3, 2)), ((2, 4), (3, 4), (97, 1)),
                  ((5, 2), (12, 2), (13, 2))]:
        for reverse in [False, True]:
            (u, a), (v, b), (w, e) = entry
            if reverse:
                v, w, b, e = w, v, e, b
            U, V, X = u**a, v**b, w**e
            zeta = F((1 if reverse else -1)*U, V)
            assert abs(1-zeta) == F(X, V) and abs(zeta) <= 1
            for k in range(1, e+1):
                Q, A0 = w**k, e//k
                assert (1-zeta).numerator % (Q**A0) == 0
            E = lcm(a, b)
            for t in range(1, E+1):
                # R/H=t/E. Choose the representative i0/a in [0,1).
                i0 = next(i for i in range(a) if (b*(F(t,E)-F(i,a))).denominator == 1)
                j0 = int(b*(F(t,E)-F(i0,a)))
                lam = -F(i0, a)
                V0 = F(u)**(-i0)*F(v)**(-j0)
                for p in (2, 3, 5, 7, 11, 13, 97):
                    assert -val(V0, p)+lam*val(zeta, p) == F(t, E)*val(V, p)
                cases += 1
    print(f"LCM checks {44**3}, signed adjustment checks {cases}")


def comparison():
    d, c1, c2, b, theta = 100, 170, F(32,1000), F(968,1000), F(2001,1000)
    omega = 1-F(d,d+1)*b
    t0 = (c2-F(1,c1))/theta
    Z0 = c1*theta*(1-t0)**(d+1)/((d+1)*b**d)
    weighted = Z0*(t0+2*(1-t0)/(d+2))
    lhs, rhs = F(85,100)*(omega-c2), (omega+weighted)/100
    assert theta/d+F(2,c1) < c2
    assert lhs > F(814,100000) > F(791,100000) > rhs
    print(f"Comparison {float(lhs):.15f} > {float(rhs):.15f}")

    # Exact counts and compression margins in four growing grids.
    errors = []
    for R, q in [(64, 1009), (100, 4001), (150, 10009), (200, 100003)]:
        D = q*c1*R
        K = ceil(D*(1+c2/R))
        M = ceil(d*R/theta)
        L = M+d
        assert F(M+1,M)*(D+q-1)+F(L,M)*(1+q) <= K
        def total(s):
            if s < 0:
                return 0, 0
            n = comb(s+d,d)
            return n, K*n-d*(n*s//(d+1))
        b0, bweight = total(ceil(b*D)-1)
        n = w = 0
        for a in range(D//q):
            h = D-q*a-1
            cutoff = min(h, K-(q*L*(a+1)+M-1)//M)
            if cutoff == h:
                continue
            n1, w1 = total(h)
            n2, w2 = total(cutoff)
            n += n1-n2
            w += w1-w2
        nratio, wratio = F(n,b0), F(w,D*b0)
        bratio = F(bweight,D*b0)
        errors.append(abs(nratio-Z0)+abs(wratio-weighted)+abs(bratio-omega))
        print(f"P/G={R:3}   count={float(nratio):.6f}  "
              f"weighted={float(wratio):.6f}  beta={float(bratio):.6f}")
    print(f"Target   count={float(Z0):.6f}  weighted={float(weighted):.6f}  "
          f"beta={float(omega):.6f}")
    assert errors[-1] < errors[0]


if __name__ == "__main__":
    exponents()
    inverse_test()
    comparison()
    print("PASS")
