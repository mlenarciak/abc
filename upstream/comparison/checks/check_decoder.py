#!/usr/bin/env python3
"""Check all nontrivial cuts in the decoder example by exact elimination."""

from collections import defaultdict
from itertools import chain, combinations, product



P = 1009


def span(rows):
    """Echelonize sparse rows over F_P. The column labels can be tuples."""
    base = {}
    for row in rows:
        work = {k: v % P for k, v in row.items() if v % P}
        while work:
            j = min(work)
            if j not in base:
                inv = pow(work[j], -1, P)
                base[j] = {k: a * inv % P for k, a in work.items()}
                break
            c = work[j]
            for k, a in base[j].items():
                b = (work.get(k, 0) - c * a) % P
                if b:
                    work[k] = b
                else:
                    work.pop(k, None)
    return list(base.values())


def make_rows(r, target, cut):
    """Each cut is specified by its side not containing M."""
    labels = [(0, 0)] if target else product((1, 2), range(r))
    matrices = defaultdict(dict)
    for a, b in labels:
        probes = [(0, 1)] if target else [(0, 1), (1, -a-1)]
        for x in range(3*r):
            alpha, s = divmod(x, r)
            hit = (alpha+a) % 3 * r + (s+b) % r
            for y in range(3*r):
                val = 1 + (y == hit)
                for u, scale in probes:
                    ids = (alpha, x, 2*y+u)
                    left = tuple(ids[i] for i in range(3) if (1 << i) & cut)
                    right = tuple(ids[i] for i in range(3) if not (1 << i) & cut)
                    matrices[(a, b, y) + right][left] = val * scale
    return span(matrices.values())


def marked_rank(m, u, c, common):
    return u**m - (u-common)**m + m * (c-common) * u**(m-1)


def cuts(r):
    d = 3*r
    # Rank of U, rank of C, dimension of their row intersection.
    table = {
        1: (3, 3, 3),
        2: (d, d, d),
        3: (d, d, d),
        4: (2*d, d, d),
        5: (6*d, 3*d, 3*d),
        6: ((2*r+4)*d, 3*d, 2*d),
        7: (2*r*d, d, 0),
    }
    for cut in range(1, 8):
        u, c = make_rows(r, False, cut), make_rows(r, True, cut)
        t = len(u) + len(c) - len(span(chain(u, c)))
        assert (len(u), len(c), t) == table[cut], (r, cut, len(u), len(c), t)
        for h in range(1, r//2 + 1):
            assert marked_rank(h, len(u), len(c), t) <= len(u)**h
    return 7


def decoder(r):
    # For output y=(delta,z), label (a,b), the ideal input is
    # basis[(delta-a) mod 3]. The decoder kills every difference there.
    d = 3*r
    disc = []
    error = []
    for a, b in product(range(3), range(r)):
        for y in range(d):
            delta, t = divmod(y, r)
            ideal = (delta-a) % 3
            err_row = {}
            rows = [dict() for _ in range(3)]
            for x in range(d):
                alpha, s = divmod(x, r)
                val = 1 + (ideal == alpha and (s+b) % r == t)
                for k, row in enumerate(rows):
                    z = val*((alpha == k) - (ideal == k))
                    assert z == ((alpha == k) - (ideal == k))
                    if z:
                        row[x] = z
                factor = ((delta-alpha) % 3) + 1
                difference = (1 - (a+1)*pow(factor, -1, P)) % P
                assert ideal != alpha or difference == 0
                assert val*difference % P == difference
                if a and difference:
                    err_row[x] = difference
            disc.extend(rows)
            if a:
                error.append(err_row)
    assert len(span(disc)) == 3
    assert len(span(error)) == 3


def rank_formula():
    cases = 0
    for u, c in product(range(1, 5), repeat=2):
        for t in range(min(c, u)+1):
            v, z = list(range(u)), list(range(t)) + list(range(u, u+c-t))
            for m in range(1, 5):
                seen = set()
                for j in range(m):
                    seen.update(product(*(z if i == j else v for i in range(m))))
                assert len(seen) == marked_rank(m, u, c, t)
                cases += 1
    return cases


def incidence():
    # The indicator of one bipartition as a signed sum of shared-label ranks.
    count = 0
    for n in range(2, 8):
        universe = set(range(n))
        sides = [set(t) | {0} for d in range(n-1)
                 for t in combinations(range(1, n), d)]
        for a in sides:
            for b in sides:
                terms = 0
                for d in range(len(universe-a)+1):
                    for z in combinations(universe-a, d):
                        block = a | set(z)
                        split = bool(block & b) and bool(block - b)
                        terms += (1 if d % 2 else -1)*split
                assert terms == (a == b)
                count += 1
    return count


def main():
    ncuts = 0
    for m in range(2, 8):
        r = 2*m
        ncuts += cuts(r)
        decoder(r)
    print("cuts, including intersections", ncuts)
    print("marked-space dimensions", rank_formula())
    print("shared-label identities", incidence())
    m = 2**67
    assert m*m > 6**19 * 3**30 * 2**36
    print("PASS")


if __name__ == "__main__":
    main()
