"""Exact finite check for L* = 1/6 + sqrt(2)/10.

Work on the enlarged rational region x >= .308, x <= y <= 1,
1.058 <= z = x+y <= 1.125. Columns are U^j V^i. Euler derivatives
of weight below nu give the moments i^d j^e for d + k e < nu.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import lcm

L = Q(77, 250)
Z = L + Q(3, 4)
CELLS = (
    (L, Q(".38"), Q(".58")),
    (Q(".42"), Q(9, 16), Q(".58")),
    (Q(".38"), Q(".42"), Q(".64")),
    (Q(".38"), Q(".42"), Q(".708")),
)
SIX = ((0, 0), (1, 0), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2))


def E(u, z):
    return u * u + (1 - 2 * u) * (1 - z + L)


@lru_cache(None)
def rank(pts, nu, k):
    """Column rank by exact elimination over Q."""
    moments = [(d, e) for e in range((nu + k - 1) // k) for d in range(nu - k * e)]
    pivots = {}
    for i, j in pts:
        col = [Q(i**d * j**e) for d, e in moments]
        for h, val in enumerate(col):
            if not val:
                continue
            if h not in pivots:
                pivots[h] = tuple(x / val for x in col)
                break
            for z in range(h, len(col)):
                col[z] -= val * pivots[h][z]
    return len(pivots)


@lru_cache(None)
def vertices(r, k, cell):
    xlo, xhi, _ = cell
    lines = {
        (1, 0, xlo),
        (1, 0, xhi),
        (1, -1, 0),
        (0, 1, 1),
        (1, 1, Z),
        (1, 1, Q(9, 8)),
    }
    for d in range(1, r + 1):
        for h in range(1, d // k + 1):
            lines.update({(d, 0, k * h), (0, d, k * h)})
    verts = set()
    for (a, b, c), (d, e, f) in combinations(sorted(lines), 2):
        det = a * e - b * d
        if det:
            x, y = Q(c * e - b * f, det), Q(a * f - c * d, det)
            if xlo <= x <= xhi and x <= y <= 1 and Z <= x + y <= Q(9, 8):
                verts.add((x, y))
    return sorted(verts)


def supports(r, nu, k, cell):
    u = cell[2]
    all_sets = set()
    for x, y in vertices(r, k, cell):
        W = (1 - u * u) * nu - ((x + y) / 2 - E(u, x + y)) * r
        if W <= (y - x) * r / 2:
            continue
        d = lcm(x.denominator, y.denominator, W.denominator)
        X, Y, H = int(d * x), int(d * y), int(d * W)
        for t in range(r + 1):
            pts = []
            for i in range(r + 1):
                lo = 2 * X * (i - t)
                hi = 2 * Y * i - 2 * X * t + 2 * H - (Y - X) * r
                for j in range(-((-lo) // (2 * d * k)), -((-hi) // (2 * d * k))):
                    assert lo <= 2 * d * k * j < hi
                    pts.append((i, j))
            if pts and pts[0][0] == 0 and pts[-1][0] == r:
                offset = min(j for _, j in pts)
                all_sets.add(tuple((i, j - offset) for i, j in pts))
    return sorted(all_sets)


def check_cell(k, cell):
    xlo, _, u = cell
    assert Q(1, 2) < u < Q(3, 4)
    if u == Q(".58"):
        assert E(u, Q(9, 8)) <= xlo
    a = 1 - u * u
    c = Z / 2 - E(u, Z)

    def disc(r):
        return 8 * c * r * (r - 1) - (2 * a * (r - 1) + 1) ** 2

    assert 2 * c > a * a and disc(19) > disc(18) > 0
    count = largest = six = excluded = 0
    for r in range(1, 18):
        for nu in range(1, r + 1):
            if r >= 2 and nu * (nu - 1) >= 2 * (r - 1) * (a * nu - c * r):
                continue
            # Endpoint monomials suffice for all k >= 12.
            assert a * nu - c * r <= min(Z * r / 2, 12 - Q(9, 16) * r)
            for s in supports(r, nu, k, cell):
                count += 1
                largest = max(largest, len(s))
                m = rank(s, nu, k)
                if m == len(s):
                    continue
                if k == 2 and r == 6 and nu == 4 and s == SIX:
                    assert m == 6
                    assert all(rank(s[:i] + s[i + 1 :], nu, k) == m for i in range(7))
                    six += 1
                else:
                    # (0,0) is the only i=0 column, independent of all others.
                    assert (k, r, nu, len(s), m) == (2, 15, 8, 21, 20)
                    assert s[0] == (0, 0) and s[1][0] > 0
                    assert rank(s[1:], nu, k) == m - 1
                    excluded += 1
    return count, largest, six, excluded


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the exact checks are enabled.")
    counts = []
    hits = dropped = 0
    for k in range(2, 12):
        results = [check_cell(k, cell) for cell in CELLS]
        counts.append(sum(c[0] for c in results))
        hits += sum(c[2] for c in results)
        dropped += sum(c[3] for c in results)
        print("k", k, "(supports, max columns, exceptional, discarded)", results)
    assert counts == [172, 85, 52, 36, 17, 10, 5, 3, 2, 0]
    assert (hits, dropped) == (2, 1)
    print("PASS", sum(counts), "supports and every k >= 12 by endpoint bounds")


if __name__ == "__main__":
    main()
