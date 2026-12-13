"""Exact finite checks for the Laurent denominator and finite-slope lemmas.

Python 3 standard library. The lattices use integer weights to include ties.
No computation here verifies the asymptotic Subspace Theorem input.
"""

from fractions import Fraction as Q
from itertools import product
from math import gcd, prod


def coords(side):
    return product(*(range(c) for c in side))


def add(a, b):
    return tuple(i + j for i, j in zip(a, b))


def weight(a, w):
    return sum(i * j for i, j in zip(a, w))


def translate(poly, index):
    return {add(a, index): z for a, z in poly.items()}


def pivots(rows, w):
    echelon = {}
    for row in rows:
        v = row.copy()
        while v:
            a = max(v, key=lambda b: (weight(b, w), b))
            if a not in echelon:
                echelon[a] = v
                break
            u = echelon[a]
            nv = {
                b: u[a] * v.get(b, 0) - v[a] * u.get(b, 0) for b in v.keys() | u.keys()
            }
            den = gcd(*nv.values())
            v = {b: z // den for b, z in nv.items() if z}
    return set(echelon)


def codimensions():
    cases = 0
    for r in range(1, 7):
        for N in range(4, 12):
            c = N + 1
            for b in coords([3] * r):
                if not any(b):
                    continue
                dim0 = c**r
                dim1 = prod(c - i for i in b)
                dim2 = prod(c - 2 * i for i in b)
                codim = dim0 - 2 * dim1 + dim2
                assert 0 <= codim * c * c <= sum(b) ** 2 * dim0
                if r == 1:
                    assert not codim
                cases += 1
    return cases


def denominator_rows():
    cases = 0
    for degree in [(1,), (2,), (1, 1), (2, 1), (2, 2), (1, 1, 1), (1, 0, 1)]:
        r = len(degree)
        zero = (0,) * r
        g = {zero: 1, degree: 2}
        if r > 1:
            g[(1,) + (0,) * (r - 1)] = 3
        # Both coprime to g by evaluating modulo g.
        for shift in [zero, (1,) + (0,) * (r - 1)]:
            f = translate(g, shift)
            f[zero] = f.get(zero, 0) + 1
            b = add(degree, shift)
            for c in (2 * max(b) + 1, 2 * max(b) + 2):
                rows = [
                    translate(P, u) for P in [f, g] for u in coords([c - i for i in b])
                ]
                W = [tuple((1 + i) * (i == j) for i in range(r)) for j in range(r)]
                W.append(tuple(-1 - i for i in range(r)))
                expected = len(rows) - prod(c - 2 * i for i in b)
                E = [pivots(rows, w) for w in W]
                assert all(len(e) == expected for e in E)
                full = list(coords([c] * r))
                assert sum(weight(a, w) for a in full for w in W) == 0
                total = sum(weight(a, w) for e, w in zip(E, W) for a in e)
                assert abs(total) <= (len(full) - expected) * (c - 1) * sum(
                    abs(i) for w in W for i in w
                )
                cases += 1
    return cases


def algebraic_rows():
    cases = 0
    for degree in range(2, 7):
        # Weights of T1, T2, z (real, first finite, second finite).
        # The two choices of T2 height distinguish allowable and excessive size.
        for E in [1, 22]:
            W = [(11, E, Q(22, degree)), (-11, 0, 0), (0, -E, 0)]
            G = {(0, 0, degree): 1, (0, 1, degree - 1): 2, (2, 0, 0): 169, (0, 0, 0): 1}
            C = sum(w[-1] for w in W)
            M = sum(max(weight(a, w) for a in G) for w in W)
            assert (M == degree * C) == (E == 1)
            for c in range(3, 8):
                for L in (degree, degree + 1, degree + 5):
                    shifts = list(coords((c - 2, c - 1, L - degree + 1)))
                    rows = [translate(G, a) for a in shifts]
                    full = set(coords((c, c, L + 1)))
                    total = 0
                    for w in W:
                        P = pivots(rows, w)
                        pivot = max(G, key=lambda a: (weight(a, w), a))
                        assert P == {add(pivot, a) for a in shifts}
                        total += sum(weight(a, w) for a in full - P)
                    assert total == c * c * C * sum(range(L + 1)) - (c - 2) * (
                        c - 1
                    ) * sum(M + u * C for u in range(L - degree + 1))
                    assert Q(
                        sum(range(L + 1)) - sum(range(L - degree + 1)), L - degree + 1
                    ) == (degree + Q(degree * (degree - 1), 2 * (L - degree + 1)))
                    cases += 1
    return cases


def denominator_and_ratio():
    cases = 0
    assert 13 == 3 * 3 + 2 * 2
    for h in range(1, 151):
        for v in range(-20, 21):
            assert [j for j in range(1, h + 1) if j * (1 + v * h) % h == 0] == [h]
            cases += 1
    for k in range(1, 8):
        for r in range(1, 40):
            for h in range(r // k + 1):
                s = Q(2 * h, r)
                assert k * s <= 2
                if k == 2 and r <= 4 and s > Q(2, 3):
                    assert s == 1
                for i in range(r + 1):
                    assert (i * s > 2 * (i // k)) == ((r - i) * s < 2 * (h - i // k))
                    cases += 1
    return cases


if __name__ == "__main__":
    print("PASS normalized codimension", codimensions())
    print("PASS exact denominator elimination", denominator_rows())
    print("PASS exact algebraic elimination", algebraic_rows())
    print("PASS Gaussian order and slopes", denominator_and_ratio())
