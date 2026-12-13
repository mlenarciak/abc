#!/usr/bin/env python3
"""Exact finite controls for prime powers on two sides of an abc triple.

Python 3 standard library only. A matrix here is a list of columns.
The elimination is over the integers and uses no floating-point rank test.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, comb, gcd, prod
from random import Random


def bezout(a, b):
    x, y, u, v = 1, 0, 0, 1
    while b:
        q, rem = divmod(a, b)
        a, b = b, rem
        x, y, u, v = u, v, x-q*u, y-q*v
    return (a, x, y) if a > 0 else (-a, -x, -y)


def basis(cols):
    """Integer column basis with positive pivots and increasing pivot rows."""
    if not cols:
        return [], []
    A = [col[:] for col in cols]
    piv = []
    for i in range(len(A[0])):
        j = len(piv)
        h = next((h for h in range(j, len(A)) if A[h][i]), None)
        if h is None:
            continue
        A[j], A[h] = A[h], A[j]
        if A[j][i] < 0:
            A[j] = [-v for v in A[j]]
        for k in range(j+1, len(A)):
            a, b = A[j][i], A[k][i]
            if not b:
                continue
            g, x, y = bezout(a, b)
            assert x*a+y*b == g and g == gcd(a, b)
            A[j], A[k] = ([x*t+y*u for t, u in zip(A[j], A[k])],
                          [(-b//g)*t+(a//g)*u for t, u in zip(A[j], A[k])])
        for k in range(j):
            c = A[k][i] // A[j][i]
            if c:
                A[k] = [t-c*u for t, u in zip(A[k], A[j])]
        piv.append(i)
    assert all(not any(col) for col in A[len(piv):])
    return A[:len(piv)], piv


def coordinates(L, v):
    """Coordinates of an element of the lattice returned by basis."""
    A, piv = L
    out = []
    for c, i in zip(A, piv):
        q, r = divmod(v[i], c[i])
        assert r == 0
        out.append(q)
        v = [x-q*y for x, y in zip(v, c)]
    assert not any(v)
    return out


def rank(cols):
    return len(basis(cols)[0])


def abs_det(cols):
    A, piv = basis(cols)
    if len(A) < len(cols):
        return 0
    assert len(cols) == len(cols[0])
    return prod(c[i] for c, i in zip(A, piv))


def saturation_index(cols):
    """GCD of maximal minors by forming the lattice of coordinate rows."""
    if not cols:
        return 1
    A, _ = basis(loop_transpose(cols))
    assert len(A) == len(cols)
    return abs_det(A)


def loop_transpose(cols):
    return [list(row) for row in zip(*cols)]


def relative_index(L, L1):
    """[L intersect span_Q(L1) : L1] even if L1 has smaller rank."""
    columns = [coordinates(L, v) for v in L1[0]]
    return saturation_index(columns)


def compositions(d, r):
    if r == 0:
        if d == 0:
            yield ()
        return
    for i in range(d+1):
        for rest in compositions(d-i, r-1):
            yield (i,)+rest


def ybinom(y, mu):
    return prod(comb(a, b) for a, b in zip(y, mu))


def inverse_bounds(rows, A, D, q, K):
    """Solve each column of the inverse and check the monotone path bound."""
    n = len(rows)
    B = [v[:] + [int(i == j) for j in range(n)] for i, v in enumerate(A)]
    for k in range(n):
        assert B[k][k] == 1
        for i in range(n):
            if k != i and B[i][k]:
                b = B[i][k]
                B[i] = [v-b*w for v, w in zip(B[i], B[k])]
    C = [v[n:] for v in B]
    assert all(B[i][:n] == [int(i == j) for j in range(n)] for i in range(n))
    cap = ceil(F(D,q))
    for j, (u, y) in enumerate(rows):
        for i, (a, mu) in enumerate(rows):
            bound = (0 if a < u else
                     (2**(cap+1))*(12*D)**(a-u)*ybinom(y, mu)*
                     (2*cap+1)**max(0, sum(y)-sum(mu)))
            assert abs(C[j][i]) <= bound
    return n*n

def unit_tests():
    cases, entries = 0, 0
    random = Random(31)
    for D, q, r in [(5, 2, 2), (6, 3, 2), (5, 3, 3), (9, 2, 1)]:
        K = D + q
        for y0 in range(D):
            rows = [(a, y) for a in range(ceil(F(D, q)))
                    for s in range(y0, D-q*a) for y in compositions(s, r)]
            n0 = {y: random.randrange(1, 5*K) for _, y in rows}
            A = [[comb(n0[y]+u, a)*ybinom(y, mu) for a, mu in rows]
                 for u, y in rows]
            T = [[(comb(n0[y], a-u)*ybinom(y, mu) if u <= a else 0)
                  for a, mu in rows] for u, y in rows]
            for j, (u, y) in enumerate(rows):
                for i in range(len(rows)):
                    diff = sum((-1)**(u-k)*comb(u,k)*A[rows.index((k, y))][i]
                               for k in range(u+1))
                    assert T[j][i] == diff
            assert abs_det(T) == abs_det(A) == 1
            cases += 1
            entries += inverse_bounds(rows, T, D, q, K)
    # Downward closure is indispensable before differencing.
    assert abs_det([[comb(4+2, 2)]]) == 15
    print(f"unit blocks {cases}, exact inverse entries {entries}")


def extend(chosen, candidates, target):
    out = chosen[:]
    for v in candidates:
        if len(out) == target:
            break
        if rank(out+[v]) > len(out):
            out.append(v)
    assert len(out) == target
    return out


def nested_lattices(flag, unit):
    """Test both the relative-index and padded full-rank constructions."""
    L = [basis(cols) for cols in flag]
    chosen = extend(unit, flag[-1], len(L[-1][0]))
    cost = 1
    changes = 0
    jumps = 0
    for i in reversed(range(len(L)-1)):
        prev = chosen[:]
        chosen = extend(chosen, flag[i], len(L[i][0]))
        step = relative_index(L[i], L[i+1])
        cost *= step
        jumps += int(step > 1)
        changes += int(len(chosen) > len(prev))
        # The additional chosen columns are independent modulo the next span.
        idx = relative_index(L[i], (chosen, []))
        assert not idx % cost
    _, pivot_rows = L[0]
    minor = [[col[i] for i in pivot_rows] for col in chosen]
    assert abs_det(minor) and not abs_det(minor) % cost

    pad = []
    rank0 = len(L[0][0])
    full_cost = 1
    prev = L[0]
    for i in range(1, len(L)):
        active = L[i][0] + pad
        assert rank(active) == len(active)
        new = extend(active, flag[i-1], rank0)
        pad.extend(new[len(active):])
        nxt = basis(flag[i]+pad)
        assert len(nxt[0]) == rank0
        C = [coordinates(prev, col) for col in nxt[0]]
        full_cost *= abs_det(C)
        prev = nxt
    terminal = [[c[i] for i in pivot_rows] for c in prev[0]]
    initial = [[c[i] for i in pivot_rows] for c in L[0][0]]
    assert abs_det(terminal) == full_cost * abs_det(initial)
    assert full_cost % cost == 0
    return changes, jumps, cost


def shell_tests():
    changes = jumps = genuine = 0
    for q, D, R in [(2, 4, 1), (3, 5, 1), (2, 4, 2), (2, 5, 2)]:
        K, N = D+q+2, q+4
        labels = [(a, y) for a in range(ceil(F(D,q)))
                  for j in range(D-q*a) for y in compositions(j, R)]
        for den in [3, 5, 7]:
            columns = {}
            limits = {}
            offsets = {}
            for m in range(N+1):
                for y in compositions(K-m, R):
                    shift = sum(F((i+1)*v, den) for i, v in enumerate(y))
                    x0 = ceil(-shift)
                    offsets[y] = x0
                    for x in range(x0, int(F(m,q)-shift//1)+2):
                        margin = m-q*(shift+x)
                        if margin >= 0:
                            columns[(x,y)] = [comb(3*K+x, a)*ybinom(y, mu)
                                              for a, mu in labels]
                            limits[(x,y)] = margin
            unit = [columns[(offsets[mu]+a,mu)] for a, mu in labels
                    if sum(mu) >= K-N]
            flag = [[v for t, v in columns.items() if limits[t] >= F(h,2)]
                    for h in range(5)]
            drops, index, _ = nested_lattices(flag, unit)
            changes += drops
            jumps += index
            genuine += 1
    print(f"nested shell flags {genuine}, rank drops {changes}, nontrivial indices {jumps}")


def abstract_flags():
    count = jumps = changes = 0
    random = Random(2026)
    for _ in range(80):
        n = random.randint(3, 8)
        lengths = [n, n, n-1, n-2, n-2, 1]
        cols = []
        flag = []
        for m in reversed(lengths):
            layer = []
            for i in range(m):
                scale = 2**random.randint(0, 4) * 3**random.randint(0, 2)
                col = [scale * (int(j == i) if j >= i else random.randint(-2,2))
                       for j in range(n)]
                layer.append(col)
            cols = layer + cols
            flag.append(cols)
        drops, index, _ = nested_lattices(flag[::-1], [])
        changes += drops
        jumps += index
        count += 1
    # Ambient saturation can decrease across a rank drop despite no relative loss.
    flag = [[[1,0],[0,105]], [[1,0]]]
    assert nested_lattices(flag, []) == (1, 0, 1)
    print(f"artificial flags {count}, rank drops {changes}, nontrivial indices {jumps}")

def tight_blocks():
    total = 0
    for p, w, n, s in product([2,3,5], [1,3], range(2,7), range(1,7)):
        if s > n:
            continue
        low = [[(p**w if j < s else 1)*int(i == j) for i in range(n)]
               for j in range(n)]
        high = [[int(i == j) for i in range(n)] for j in range(n)]
        bottom = [[p**w * int(i == j and i < s) for i in range(n)]
                  for j in range(n)]
        mixed = [x+y for x, y in zip(low+high, bottom+high)]
        assert rank(mixed) == 2*n-s and abs_det(low)*abs_det(high) == p**(w*s)
        total += 1
    print(f"sharp rank-defect blocks {total}")


def lifted_band():
    total = columns = 0
    for a, q, m0 in product([2, 3, 5], [23, 29], [13, 21, 33]):
        for r in [2,3]:
            # χ=3, h=1, g_i=3*g_{i-1}+1. Here q is the larger prime.
            labels = [(3**i-1)//2 for i in range(r)]
            M = (3**r-1)//2
            D1 = q+3
            width = ceil(F(D1,M))+r+2
            assert 0 < width < q
            capacity = 3*D1+r+1
            qratio = F(q,a)
            target = qratio*F(m0*5-3,5)
            offset = target//1-1
            W = (2*width+4)/qratio
            polynomial_rows = [mu for i in range(4) for mu in compositions(i,r-1)]
            candidates = []
            for n in range(capacity+1):
                for Y in compositions(n,r-1):
                    y = (capacity-n,)+Y
                    v = sum(h*i for h,i in zip(labels, y))
                    x = (M*offset+v)//(M*q)
                    j = M*offset+v-M*q*x
                    if j > M*width:
                        continue
                    # Perturb the centers of the prescribed arcs, then
                    # compare the exact smaller band with the lifted one.
                    adjusted = q*x-F(v,M)+F(sum(y[::2]),2*capacity)
                    assert 0 <= target-adjusted <= W*qratio
                    candidates.append([ybinom(Y, mu) for mu in polynomial_rows])
            assert rank(candidates) == len(polynomial_rows)
            columns += len(candidates)
            total += 1
    print(f"lifted narrow bands {total}, verified columns {columns}")


if __name__ == "__main__":
    unit_tests()
    shell_tests()
    abstract_flags()
    tight_blocks()
    lifted_band()
    print("PASS")
