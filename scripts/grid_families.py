"""Finite controls for Bounding the number of families on a power grid.

All calculations are exact and use the Python standard library. The script
checks finite identities and examples, not the general existence of a
finite cover. That argument is in the paper.
"""

from fractions import Fraction
from itertools import chain, pairwise, permutations, product
from math import comb, prod
from random import Random


def compose(g, h):
    """Permutation action on the left."""
    return tuple(g[i] for i in h)


def pair_mul(g, h):
    return tuple(compose(x, y) for x, y in zip(g, h))


def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))


def pair_inv(g):
    return tuple(inverse(x) for x in g)


def check_ordered_paths():
    # Initial action fixes each marked root. Final action is diagonal.
    checked = 0
    for d, length in ((2, 4), (3, 3), (4, 1)):
        roots = list(range(d))
        labels = list(permutations(roots))
        ordered = list(product(labels, repeat=2))
        identity = (tuple(roots), tuple(roots))
        # Base d positional weights distinguish the ordered sums at zero.
        sums = {sum(x * d**i for i, x in enumerate(chain(*label))) for label in ordered}
        assert len(sums) == len(ordered)
        for start in ordered:
            if start[0][0] != 0 or start[1][0] != 0:
                continue
            for final in labels:
                end = (final, final)
                for middle in product(ordered, repeat=length - 1):
                    nodes = (start,) + middle + (end,)
                    answer = identity
                    for a, b in pairwise(nodes):
                        step = pair_mul(pair_inv(b), a)
                        answer = pair_mul(step, answer)
                    assert answer == pair_mul(pair_inv(end), start)
                    assert answer[0][0] == answer[1][0]
                    checked += 1
    return checked


def check_root_interpolation():
    # Numerator in the identity certificate. Delta clears all differences.
    x = (-7, -4, 1, 3, 12)
    indices = range(len(x))
    delta = prod((x[i] - x[j]) ** 2 for i in indices for j in indices if i < j)
    checked = 0
    for y in permutations((-5, 1, 8, 14, 20)):
        for mask in range(1, 1 << len(x)):
            orbit = [i for i in indices if mask & (1 << i)]
            numerators = {}
            for i in orbit:
                divisor = prod(x[i] - x[j] for j in orbit if i != j)
                assert delta % divisor == 0
                numerators[i] = y[i] * (delta // divisor)
            for k in orbit:
                image = sum(
                    numerators[i] * prod(x[k] - x[j] for j in orbit if i != j)
                    for i in orbit
                )
                assert image == delta * y[k]
                checked += 1
    return checked


Q = 29


def F(n):
    return 1 + 169 * Q ** (2 * n)


def generalized_choose(t, i):
    return comb(t, i) if t >= 0 else (-1) ** i * comb(i - t - 1, i)


def rotate(terms, n):
    period = 2 * n
    residues = sorted({a % period for a, _ in terms})
    gaps = [b - a for a, b in zip(residues, residues[1:] + [residues[0] + period])]
    start = residues[(gaps.index(max(gaps)) + 1) % len(residues)]
    rotated = []
    for a, c in terms:
        u = start + (a - start) % period
        t, r = divmod(a - u, period)
        assert r == 0
        rotated.append((u, t, c))
    assert len(terms) * (max(u for u, _, _ in rotated) - start) <= period * (
        len(terms) - 1
    )
    return rotated


def check_stripping():
    # Build A=F_n^e times a sum of two signed powers, in compressed notation.
    # A crossing the cyclic cut gives a negative t in the Taylor coefficients.
    checked = 0
    negative = 0
    rng = Random(29)
    for n in range(24, 64):
        for e in range(5):
            for a, b in (
                (1, 2 * n - 2),
                (0, n // 2),
                (rng.randrange(n), rng.randrange(n, 2 * n)),
            ):
                for sign in (-1, 1):
                    terms = [
                        (u + 2 * n * j, c * 169**j * comb(e, j))
                        for u, c in ((a, 1), (b, sign))
                        for j in range(e + 1)
                    ]
                    value = sum(c * Q**u for u, c in terms)
                    modulus = F(n)
                    assert value == modulus**e * (Q**a + sign * Q**b)
                    assert value % modulus ** (e + 1)
                    data = rotate(terms, n)
                    if any(t < 0 for _, t, _ in data):
                        negative += 1
                    expansion = Fraction(0)
                    for i in range(e + 3):
                        coeff = sum(
                            c
                            * Fraction(-169) ** (-t)
                            * (-1) ** i
                            * generalized_choose(t, i)
                            * Q**u
                            for u, t, c in data
                        )
                        if i < e:
                            assert not coeff
                        if i == e:
                            assert coeff
                        expansion += coeff * modulus**i
                        assert (value - expansion).numerator % modulus ** (i + 1) == 0
                        checked += 1
    assert negative > 0
    return checked, negative


def check_extreme_divisibility():
    # R/S=p in both branches. In the first branch R=p, S=1.
    # In the second one R=F_n, S=F_n/p. This second model illustrates
    # why a whole-power-stripped extreme cannot contain S^2.
    checked = 0
    for n, p in ((3, 25), (8, 5), (24, 17), (128, 25), (453, 257)):
        modulus = F(n)
        assert modulus % (p * p) == 0
        for R, S, branch in ((p, 1, 0), (modulus, modulus // p, 1)):
            assert R == p * S
            extremes = (R, S)
            for e in range(5):
                for j in (1, 2):
                    A = modulus**e * extremes[branch] ** j
                    quotient = A // modulus**e
                    assert quotient % p**j == 0
                    if branch == 1:
                        assert quotient % (modulus // p) == 0
                        assert modulus // p > Q**n
                        if j == 2:
                            assert quotient % modulus == 0
                    else:
                        assert quotient % modulus != 0
                    checked += 1
        H = modulus // p**2
        for b in range(1, 300):
            assert (b * H % modulus == 0) == (b % p**2 == 0)
            checked += 1
    return checked


if __name__ == "__main__":
    for test in (
        check_ordered_paths,
        check_root_interpolation,
        check_stripping,
        check_extreme_divisibility,
    ):
        print(test.__name__, "PASS", test())
