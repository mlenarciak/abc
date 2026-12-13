"""Finite checks for the translated spaces and the trace substitutions of Note 148."""

from collections import defaultdict
from itertools import product
from math import comb, isqrt


def translate(f, a, b):
    """Substitute X+a[1]*T^a[0], Y+b[1]*T^b[0] in an integer Laurent polynomial."""
    out = defaultdict(int)
    for (e, i, j), c in f.items():
        for r, s in product(range(i + 1), range(j + 1)):
            factor = comb(i, r) * comb(j, s) * a[1] ** r * b[1] ** s
            out[e + r * a[0] + s * b[0], i - r, j - s] += c * factor
    return {m: x for m, x in out.items() if x}


def bounds(support):
    return tuple(
        max((abs_sign * e + 2 * (i + j)) if abs_sign else i + j for e, i, j in support)
        for abs_sign in (0, -1, 1)
    )


def shift(m, w):
    return tuple(i + j for i, j in zip(m, w, strict=True))


def window(d, n):
    return {
        (e, i, j)
        for i in range(d + 1)
        for j in range(d + 1 - i)
        for e in range(-n + 2 * (i + j), n - 2 * (i + j) + 1)
    }


def test_pivots():
    source = [
        {(0, 2, 0): 1, (0, 0, 1): -1, (-1, 0, 0): 1},
        {(-3, 1, 1): 1, (1, 1, 0): 2, (2, 0, 1): -1},
        {(2, 0, 3): 1, (-2, 3, 0): 2, (0, 2, 1): 1, (1, 1, 0): -4, (4, 0, 0): 2},
    ]
    # The first component of a center is the T exponent.
    centers = [
        ((0, 0), (0, 0)),
        ((1, 1), (-1, 1)),
        ((-2, 2), (2, -3)),
        ((2, -1), (2, 2)),
    ]
    weights = (1, -3, 0, 2)
    assert sum(weights) == 0
    count = 0
    for f, d in product(source, (3, 4, 5)):
        n = 2 * d + 4
        box = window(d, n)
        # A multiplier need not be inside the box. Anchor one term and
        # test the others without using the predicted degree bounds.
        anchor = next(iter(f))
        candidates = {shift(m, tuple(-i for i in anchor)) for m in box}
        multipliers = {
            m
            for m in candidates
            if min(m[1:]) >= 0 and all(shift(m, u) in box for u in f)
        }
        assert (0, 0, 0) in multipliers
        lost = 0
        cost = 0
        for sign, (a, b) in zip(weights, centers, strict=True):
            fv = translate(f, a, b)
            assert translate(fv, (a[0], -a[1]), (b[0], -b[1])) == f
            assert bounds(fv) == bounds(f)
            assert all(translate({m: 1}, a, b).keys() <= box for m in box)
            pivot = max(fv, key=lambda m: (sign * m[0], m))
            deleted = set()
            for m in multipliers:
                row = {shift(m, u) for u in fv}
                assert row <= box
                lead = max(row, key=lambda u: (sign * u[0], u))
                assert lead == shift(m, pivot)
                deleted.add(lead)
            assert len(deleted) == len(multipliers)
            lost += sum(sign * u[0] for u in deleted)
            cost += sign * pivot[0]
            count += len(deleted)
        assert lost == cost * len(multipliers)
    return count


def conjugate_floors(n, a, b, q):
    """Exact floors of the two irrational powers ((a ± b√5)/q)^n."""
    x, y = 1, 0
    for _ in range(n):
        x, y = a * x + 5 * b * y, b * x + a * y
    den = q**n
    t = isqrt(5 * y * y)
    assert t * t < 5 * y * y < (t + 1) ** 2
    assert (2 * x) % den == 0
    # floor of the negative irrational part is -t-1.
    return (x + t) // den, (x - t - 1) // den, 2 * x // den


def test_traces():
    for n in range(1, 151):
        x, y, t = conjugate_floors(n, 5, 1, 2)
        assert x + y == t - 1
        x, y, t = conjugate_floors(n, 1, 1, 2)
        assert y == -(n % 2)
        assert x == t - 1 + n % 2
        # 1+√5 and √5-1 have opposite signs under conjugation.
        x, y, t = conjugate_floors(n, 1, 1, 1)
        z = -y - 1 if n % 2 else y
        assert x + (-1) ** n * z == t - 1 + n % 2
        assert (isqrt(2**n) ** 2 == 2**n) == (n % 2 == 0)


if __name__ == "__main__":
    total = test_pivots()
    test_traces()
    print(f"Checked {total} translated pivots and four trace examples through n=150.")
