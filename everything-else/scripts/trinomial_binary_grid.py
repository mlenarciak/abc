"""Exact small sublattice checks for the binary-probe interpolation lemma.

Only integer arithmetic, with matrix ranks checked modulo a prime. HNF basis
vectors are rows. This exercises the actual 3K bound on y, nontrivial lifts,
and repeated classes in the binary addition chains. We test single blocks
of both sizes and the two families together on a translated grid.
"""
from functools import lru_cache
from itertools import product
from math import comb, isqrt

P = 65521
assert all(P % k for k in range(2, 1 + isqrt(P)))


def tuples_at_total(dim, total):
    if dim == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for v in tuples_at_total(dim - 1, total - i):
                yield (i,) + v


def box(dim, cap):
    for d in range(cap + 1):
        yield from tuples_at_total(dim, d)


@lru_cache(maxsize=None)
def bn(m, j):
    return comb(m, j) if m >= 0 else (-1)**j * comb(j - m - 1, j)


def add(v, w):
    return tuple(x + y for x, y in zip(v, w))


def mul(x, v):
    return tuple(x * y for y in v)


def lin(y, V):
    return tuple(sum(u * v for u, v in zip(y, col)) for col in zip(*V))


def check(B, r, q, mode='mixed'):
    b = len(B)
    assert b in (1, 2)
    if b == 1:
        delta, adj = B[0][0], ((1,),)
    else:
        (a, c), (d, e) = B
        delta, adj = a * e - c * d, ((e, -c), (-d, a))
    assert delta >= 1
    zero = (0,) * b

    def canon(v):
        return tuple(j % (r * delta) for j in lin(v, adj))

    def member(v):
        return all(not (j % delta) for j in lin(v, adj))

    G = {}
    power_bound = (r * delta - 1).bit_length()
    for i in range(b):
        for j in range(power_bound + 1):
            v = tuple(int(i == k) * (1 << j) for k in range(b))
            G.setdefault(canon(v), v)
    for row in B:
        s = zero
        for i, t in enumerate(row):
            for j in range(power_bound + 1):
                if (r * t) >> j & 1:
                    v = tuple(int(i == k) * (1 << j) for k in range(b))
                    s = add(s, v)
                    G.setdefault(canon(s), s)
        assert s == mul(r, row) and canon(s) == zero
    del G[zero]
    V = [add(v, mul((1 if j % 2 else -1) * r, B[j % b]))
         for j, v in enumerate(G.values())]
    assert all(canon(v) == g for g, v in zip(G, V))
    M = len(V)
    D = r * q
    K = (2 * r + b) * q
    top = 2 * D if mode == "strip" else D
    w = B[0]
    z = tuple(3 + 2 * i for i in range(b))
    t = tuple(11 + 2 * i for i in range(M))

    def power(base, exponent):
        result = 1
        for num, a in zip(base, exponent):
            result = result * pow(num, a, P) % P
        return result

    assert power(z, w) != 1
    # Every class has a representative in the triangular HNF box.
    # This gives the sharper length check below at tiny q.
    assert sum((r * B[i][i] - 1).bit_length() for i in range(b)) < K
    rows = [a + m for a in box(b, (top - 1) // q)
            for m in box(M, top - 1 - q * sum(a))]
    m0 = M + b + 2
    erows = [an for an in rows
             if mode == 'mixed' and m0 * (q * sum(an[:b]) + sum(an[b:])) < (m0 - 1) * D]
    nrows = len(rows) + len(erows)
    assert mode != 'mixed' or len(rows) < 4 * len(erows)
    pivots = {}
    tested = 0

    def evalrow(xy, an):
        z = 1
        for w, t in zip(xy, an):
            if t:
                z *= bn(w, t)
                if z == 0:
                    break
        return z % P

    for y in box(M, 3 * K):
        vy = lin(y, V)
        intervals = [range(-(v // D), (K - 1 - v) // D + 1) for v in vy]
        for x in product(*intervals):
            if not member(x):
                continue
            assert all(0 <= u < K for u in add(mul(D, x), vy))
            for xp in (x, add(x, w)) if erows else (x,):
                tested += 1
                a = [evalrow(xp+y, en) for en in rows]
                if erows:
                    exp = power(z, xp) * power(t, y) % P
                    a.extend(exp * evalrow(xp+y, en) % P for en in erows)
                for i, ai in enumerate(a):
                    if not ai:
                        continue
                    if i not in pivots:
                        inv = pow(ai, -1, P)
                        pivots[i] = [v * inv % P for v in a[i:]]
                        break
                    for j, v in enumerate(pivots[i], i):
                        a[j] = (a[j] - v * ai) % P
                if len(pivots) == nrows:
                    print("PASS", mode, "B", B, "r q", r, q, "labels", M, "rank", nrows,
                          "tested", tested, "y_max", sum(y))
                    return nrows
    raise AssertionError((B, r, q, len(pivots), nrows))


def main():
    ranks = 0
    for B in [((1,),), ((2,),), ((3,),), ((5,),), ((7,),),
              ((1, 0), (0, 1)), ((1, 1), (0, 2)), ((2, 1), (0, 2)),
              ((2, 1), (0, 3)), ((3, 1), (0, 2))]:
        ranks += check(B, 2, 2)
    ranks += check(((1,),), 3, 2)
    ranks += check(((2,),), 2, 3)
    assert ranks == 943
    print("PASS 12 mixed grids, total rows =", ranks)
    for B in [((1,),), ((2,),), ((3,),), ((1, 0), (0, 1)), ((1, 1), (0, 2))]:
        ranks += check(B, 2, 2, "strip")
    assert ranks == 1661
    print("PASS 17 grids, combined rows =", ranks)


if __name__ == "__main__":
    main()
