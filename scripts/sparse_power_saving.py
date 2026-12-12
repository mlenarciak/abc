"""Exact finite controls for sparse-divisors.tex. Python 3, stdlib only.

Checks compression, the quotient formula at the moving roots, common
factor removal, both absolute values of the resultant and coefficient costs.
Uses integer Bareiss determinants after simultaneous denominator clearing.
"""

from fractions import Fraction as F
from math import comb, gcd, lcm
from random import Random

q = 29


def trim(values):
    while values and values[-1] == 0:
        values.pop()
    return values


def polynomial(terms):
    out = [F(0)] * (1 + max(a for a, b, c in terms))
    for a, b, c in terms:
        out[a] += c * F(q) ** b
    return trim(out)


def evaluate(coefficients, x):
    result = F(0)
    for c in reversed(coefficients):
        result = result * x + c
    return result


def remainder(poly, divisor):
    coeff = list(map(F, poly))
    while len(coeff) >= len(divisor):
        r = coeff[-1] / divisor[-1]
        shift = len(coeff) - len(divisor)
        for i, c in enumerate(divisor):
            coeff[i + shift] -= r * c
        trim(coeff)
    return coeff


def determinant(matrix):
    rows = [r[:] for r in matrix]
    size = len(rows)
    previous = sign = 1
    for i in range(size - 1):
        pivot = next((j for j in range(i, size) if rows[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            rows[pivot], rows[i] = rows[i], rows[pivot]
            sign = -sign
        top = rows[i]
        for j in range(i + 1, size):
            row = rows[j]
            for k in range(i + 1, size):
                row[k], rem = divmod(row[k] * top[i] - row[i] * top[k], previous)
                assert rem == 0
            row[i] = 0
        previous = top[i]
    return sign * rows[-1][-1]


def resultant_up_to_sign(left, right):
    assert all(isinstance(t, int) for t in left)
    denominator = lcm(*(c.denominator for c in right))
    right = [int(c * denominator) for c in right]
    a, b = len(left) - 1, len(right) - 1
    rows = [[0] * i + left + [0] * (b - 1 - i) for i in range(b)]
    rows += [[0] * i + right + [0] * (a - 1 - i) for i in range(a)]
    return F(determinant(rows), denominator**a)


def remove_q(n):
    assert n != 0
    while n % q == 0:
        n //= q
    return abs(n)


def compressed(n, exponents, Q):
    assert min(exponents) == 0 and Q >= 1
    r = len(exponents) - 1
    for h in range(1, int(Q**r) + 1):
        a = [(2 * h * w + n) // (2 * n) for w in exponents]
        if max(abs(h * w - i * n) for i, w in zip(a, exponents)) * Q <= n:
            t, v = divmod(n, h)
            for i, w in zip(a, exponents):
                b = w - t * i
                assert h * b - v * i == h * w - i * n
                assert i * n <= h * max(exponents) + n
                if max(exponents) <= n:
                    assert i <= h
            return h
    raise AssertionError("Dirichlet box bound")


def root_control(n, p, h, z, seed):
    assert (1 + 169 * q ** (2 * n)) % (p * p) == 0
    t, v = divmod(n, h)
    C = [1] + [0] * (2 * h - 1) + [169 * q ** (2 * v)]
    assert evaluate(C, q**t) == 1 + 169 * q ** (2 * n)
    a = seed.randrange(1, 2 * h) + 2 * h * seed.randrange(3)
    b = seed.randrange(-6, 8)
    d = -pow(q, t * a + b, p)
    terms = [(a, b, 1), (0, 0, d)]
    G = polynomial(terms)
    assert evaluate(G, q**t).numerator % p == 0
    all_terms = [
        (i + 2 * h * j, l + 2 * v * j, c * comb(z, j) * 169**j)
        for i, l, c in terms
        for j in range(z + 1)
    ]
    B = polynomial(all_terms)
    assert evaluate(B, q**t) == evaluate(C, q**t) ** z * evaluate(G, q**t)
    D, L = len(B) - 1, sum(abs(c) for i, l, c in all_terms)
    hE = max(abs(h * l - v * i) for i, l, c in all_terms)

    reduced_terms = []
    for i, l, c in all_terms:
        if i >= len(G):
            continue
        top = z + (len(G) - 1 - i) // (2 * h)
        assert comb(top, z) ** (2 * h) <= 2**D
        reduced_terms.append((i, l, c * comb(top, z)))
    assert remainder(polynomial(reduced_terms), C) == remainder(G, C)
    R = resultant_up_to_sign(C, G)
    assert R != 0 and remove_q(R.denominator) == 1
    norm = remove_q(R.numerator)
    assert norm % p == 0
    assert norm <= L ** (2 * h) * (338 if z else 169) ** D * q ** (4 * hE)


def main():
    rand = Random(829)
    compressions = 0
    for _ in range(500):
        n = rand.randrange(2, 1000)
        exps = [0] + [rand.randrange(0, 3 * n) for _ in range(rand.randrange(5))]
        Q = F(rand.randrange(3, 16), 3)
        compressed(n, exps, Q)
        compressions += 1
    roots = factors = 0
    for n, p in ((3, 5), (3, 25), (24, 17), (48, 5)):
        for h in range(1, 5):
            for z in range(4):
                root_control(n, p, h, z, rand)
                roots += 1
        P = 1 + 169 * q ** (2 * n)
        for i in range(5):
            for j in range(5):
                c = gcd(P**i, p * P**j)
                x, y = p * P**j // c, -(P**i) // c
                assert P**i * x + p * P**j * y == 0
                assert x % p == 0 if i <= j else y % (P // p) == 0
                factors += 1
    exact_rows = {
        (1, 0): ([14, 15, 28, 30], 2),
        (2, 0): ([420, 421, 840, 842], 170),
        (3, 1): ([813, 871], 157),
        (4, 1): ([23576, 25260], 170),
        (6, 2): ([706441, 708123], 170),
    }
    residues = 0
    for (a, b), (row, least) in exact_rows.items():
        divisors = sorted(
            u // v
            for u in (q**a - 1, q**a + 1)
            for v in ((1, 2) if b == 0 else (q**b - 1, q**b + 1))
            if u % v == 0
        )
        assert divisors == row and all(pow(q, 2 * a, d) == 1 for d in row)
        vals = [(1 + 169 * q ** (2 * j)) % d for j in range(a) for d in row]
        assert min(vals) == least > 0
        residues += len(vals)
    assert 170 * 3 < 29**2
    print(
        f"PASS {compressions} compressions, {roots} exact resultant controls,"
        f" {factors} common-factor cases, {residues} terminal residues"
    )


if __name__ == "__main__":
    main()
