"""Exact finite controls for simultaneous contact and a repeated special fiber.

Only Python's standard library is needed. The rank checks use fraction-free
integer elimination over Q. These computations illustrate finite steps, not
the asymptotic theorem.
"""

from fractions import Fraction as Q
from math import ceil, gcd, prod
from random import Random


def polygon(slopes, weights):
    """Check all contacts by exact intercepts and by cumulative widths."""
    n = len(slopes)
    assert n == len(weights)
    assert all(r >= 0 for r in slopes) and all(w >= 0 for w in weights)
    assert slopes == sorted(slopes, reverse=True)
    total = sum(weights)
    height = sum(w * r for r, w in zip(slopes, weights))
    intercept = [sum(w * min(r, t) for t, w in zip(slopes, weights)) for r in slopes]
    energy = sum(w * h for w, h in zip(weights, intercept))
    drops = [r - t for r, t in zip(slopes, slopes[1:] + [0])]
    widths = [sum(weights[: i + 1]) for i in range(n)]
    assert all(d >= 0 for d in drops)
    assert all(sum(drops[i:]) == r for i, r in enumerate(slopes))
    assert height == sum(d * x for d, x in zip(drops, widths))
    assert energy == sum(d * x**2 for d, x in zip(drops, widths))
    assert energy <= total * height
    if n:
        assert energy >= total**2 * min(slopes)
    count = 0
    for b in range(ceil(total) + 1):
        peak = max([0] + [h - r * b for h, r in zip(intercept, slopes)])
        assert peak == sum(d * max(0, x - b) for d, x in zip(drops, widths))
        if b >= total:
            assert peak == 0
        count += ceil(peak)
    assert count <= 1 + total + height + energy / 2
    return count, energy


def check_polygons():
    rnd = Random(290013)
    tests, contacts = 0, 0
    for n in range(10):
        for _ in range(40):
            slopes = sorted(
                (Q(rnd.randrange(21), rnd.randrange(1, 7)) for _ in range(n)),
                reverse=True,
            )
            weights = [Q(rnd.randrange(8), rnd.randrange(1, 8)) for _ in range(n)]
            count, energy = polygon(slopes, weights)
            scale = Q(rnd.randrange(6), rnd.randrange(1, 6))
            more, scaled = polygon(slopes, [scale * w for w in weights])
            assert scaled == scale**2 * energy
            contacts += count + more
            tests += 2
    return tests, contacts


def add_term(v, key, coeff):
    c = v.get(key, 0) + coeff
    if c:
        v[key] = c
    else:
        v.pop(key, None)


def add_vectors(v, a, w, b):
    out = {}
    for z, k in ((v, a), (w, b)):
        for t, c in z.items():
            add_term(out, t, k * c)
    return out


def rank(columns):
    """Integer elimination, normalizing the content of each new column."""
    pivots = {}
    for col in columns:
        v = col
        while v:
            i = max(v)
            if i not in pivots:
                pivots[i] = v
                break
            u = pivots[i]
            v = add_vectors(v, u[i], u, -v[i])
            if v:
                content = gcd(*v.values())
                v = {t: c // content for t, c in v.items()}
    return len(pivots)


def check_crt_contact(C):
    """Basis P^a W^b U^e Y^j for the quotient by the monomial ideal
    complementary to C in Q[P,W,U,Y]/(U^2-W+1,(Y-U)^2(Y-1)+P+W).
    At P=W=0 the factors over Q(i) have dimensions 2 and 1, with a
    repeated root i. The idempotents are 1-u and u=U(Y-U)^2/2.
    """
    assert C and all(
        (a == 0 or (a - 1, b) in C) and (b == 0 or (a, b - 1) in C) for a, b in C
    )
    depth = 1 + max(a + b for a, b in C)
    keys = [(a, b, e, j) for a, b in sorted(C) for e in range(2) for j in range(3)]

    def mul_U(v):
        out = {}
        for (a, b, e, j), c in v.items():
            if not e:
                add_term(out, (a, b, 1, j), c)
            else:
                add_term(out, (a, b, 0, j), -c)
                if (a, b + 1) in C:
                    add_term(out, (a, b + 1, 0, j), c)
        return out

    def mul_Y(v):
        out = {}
        for (a, b, e, j), c in v.items():
            if j < 2:
                add_term(out, (a, b, e, j + 1), c)
            else:
                # Y^3=(1+2U)Y^2 + (1-2U-W)Y - 1-P.
                for k, s in ((2, 1), (1, 1), (0, -1)):
                    add_term(out, (a, b, e, k), s * c)
                for k, s in ((2, 2), (1, -2)):
                    for t, d in mul_U({(a, b, e, k): s * c}).items():
                        add_term(out, t, d)
                if (a, b + 1) in C:
                    add_term(out, (a, b + 1, e, 1), -c)
                if (a + 1, b) in C:
                    add_term(out, (a + 1, b, e, 0), -c)
        return out

    def mul_Y_minus_U(v):
        return add_vectors(mul_Y(v), 1, mul_U(v), -1)

    def m1(v):
        return mul_U(mul_Y_minus_U(mul_Y_minus_U(v)))

    def m0(v):
        return add_vectors(v, 2, m1(v), -1)

    def power(f, v):
        for _ in range(depth):
            v = f(v)
        return v

    # m1 and m0 are twice the respective idempotent lifts. Their depth-th
    # powers annihilate the other primary summands.
    cols0, cols1 = [], []
    for key in keys:
        v = {key: 1}
        assert mul_U(mul_Y(v)) == mul_Y(mul_U(v))
        assert not power(m0, power(m1, v))
        cols0.append(power(m0, v))
        cols1.append(power(m1, v))
    assert rank(cols0) == 4 * len(C)
    assert rank(cols1) == 2 * len(C)
    assert rank(cols0 + cols1) == 6 * len(C)
    return 6 * len(C)


def check_crt():
    cases = []
    for u in range(1, 8):
        for k in (1, 2, 3):
            C = {(a, b) for a in range(u) for b in range(u) if a + k * b < u}
            cases.append(C)
    cases.append(
        {(a, b) for a in range(9) for b in range(5) if a + 4 * b < 9 or a + b < 5}
    )
    cases.append({(a, b) for a in range(4) for b in range(4)})
    return len(cases), sum(check_crt_contact(C) for C in cases)


def check_examples():
    """Check primary degrees and assignments on exact arithmetic examples."""
    x = 13 * 29**3
    F = 1 + x * x
    assert F == 100525141250 and F % 25 == 0 and 2 * 5**2 - 1 == 7**2
    assert all(2 * t * t % 29 != 1 for t in range(29))
    assert 4 * 6 < 3 * 9
    for d in range(1, 13):
        for y in range(-25, 26):
            vals = [prod(Q(y - h, j - h) for h in range(d) if h != j) for j in range(d)]
            assert sum(vals) == 1
            for ell in (2, 3, 5, 7, 11, 13, 17, 19, 23):
                if ell < d or not any((y - j) % ell == 0 for j in range(d)):
                    continue
                assert all(z.denominator % ell for z in vals)
                assert [j for j, z in enumerate(vals) if z.numerator % ell] == [y % ell]
    # The finite Cauchy bound for the degrees of the occupied factors.
    rng = Random(1129)
    for _ in range(1000):
        pairs = [
            (rng.randrange(1, 6), Q(rng.randrange(1, 15), 20))
            for _ in range(rng.randrange(1, 9))
        ]
        assert sum(m for _, m in pairs) ** 2 <= sum(
            Q(m * m, f) for f, m in pairs
        ) * sum(f for f, _ in pairs)
    return 12 * 51, 1000


if __name__ == "__main__":
    print("polygon profiles / lattice contacts PASS", check_polygons())
    print("repeated-fiber ideals / quotient dimensions PASS", check_crt())
    print("interpolation / degree inequalities PASS", check_examples())
