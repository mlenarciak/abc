"""Exact controls for Papers 17 and 19.  The estimates for growing grids are written proofs."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt, prod


def factors(n):
    return [p for p in range(2, n + 1) if n % p == 0
            and all(p % j for j in range(2, isqrt(p) + 1))]


def weights(R):
    """Expand w and w squared at all reduced frequencies as rational coefficients."""
    support = {d: factors(d) for d in range(1, R + 1)}
    support = {d: ps for d, ps in support.items() if prod(ps) == d}
    coeff = {}
    G = Fraction()
    for d, ps in support.items():
        w = Fraction((-1)**len(ps), prod(p - 1 for p in ps))
        G += abs(w)
        for a in range(d):
            if gcd(a, d) == 1:
                coeff[Fraction(a, d)] = w
    square = defaultdict(Fraction)
    for x, u in coeff.items():
        for y, v in coeff.items():
            square[(x + y) % 1] += u * v
    assert square[0] == G
    for z, c in square.items():
        b = z.denominator
        ps = factors(b)
        assert b == prod(ps) and b <= R**2
        assert abs(c) * prod(p - 1 for p in ps) <= G * 3**len(ps)
        assert c == square[Fraction(1, b) % 1]
    grouped = {z.denominator: c for z, c in square.items()}
    square_ps = {d: factors(d) for d in grouped}

    def ramanujan(ps, n):
        return prod(p - 1 if n % p == 0 else -1 for p in ps)

    for n in range(1, 202):
        w = sum(coeff[Fraction(1, d) % 1] * ramanujan(ps, n)
                for d, ps in support.items())
        if n > R and all(n % j for j in range(2, isqrt(n) + 1)):
            assert w == G
        assert w*w == sum(c * ramanujan(square_ps[d], n) for d, c in grouped.items())
    return len(square)


def indices(length, cap):
    """All nonnegative integer vectors of sum at most cap."""
    if not length:
        yield ()
        return
    for h in range(cap + 1):
        for v in indices(length - 1, cap - h):
            yield (h, *v)


def binomial(a, b):
    return prod(comb(n, k) for n, k in zip(a, b, strict=True))


def power(a, b):
    return prod(n**k for n, k in zip(a, b, strict=True))


def rank(rows, p):
    pivots = {}
    for row in rows:
        a = {i: x % p for i, x in enumerate(row) if x % p}
        while a:
            i = min(a)
            if i not in pivots:
                h = pow(a[i], -1, p)
                pivots[i] = {j: x*h % p for j, x in a.items()}
                break
            h = a[i]
            for j, x in pivots[i].items():
                v = (a.get(j, 0) - h*x) % p
                if v:
                    a[j] = v
                else:
                    a.pop(j, None)
    return len(pivots)


def grid(k, r, q, *, binary=False):
    """Test the strip, either with all labels or with the binary generators of Paper 19."""
    D, K = r*q, (r+k)*q
    if binary:
        assert r >= k and r > 1 and r & (r - 1) == 0
        labels = [tuple((1 << h) if i == j else 0 for j in range(k))
                  for i in range(k) for h in range(r.bit_length()-1)]
    else:
        labels = list(product(range(r), repeat=k))
    s = len(labels)
    v = [tuple(a + r*((i + 2*j) % 5 - 2) for j, a in enumerate(g))
         for i, g in enumerate(labels)]
    points = []
    for y in indices(s, 2*K+s if binary else K):
        z = [sum(t*h[j] for t, h in zip(y, v, strict=True)) for j in range(k)]
        for x in product(*(range(-(a//D), (K-1-a)//D+1) for a in z)):
            assert all(0 <= D*b+a < K for a, b in zip(z, x, strict=True))
            points.append((x, y))
    shift = [min(x[j] for x, _ in points) for j in range(k)]
    points = [(tuple(a-b for a, b in zip(x, shift, strict=True)), y) for x, y in points]
    A = [(a, nu) for a in indices(k, r-1) for nu in indices(s, D-1-q*sum(a))]
    B = list(indices(s, (D-1)//2))
    ell = 5
    Z = tuple(1+(i+1)*ell**q for i in range(k))
    T = tuple(1+(i+1)*ell for i in range(s))
    dZ, dT = tuple(i-1 for i in Z), tuple(i-1 for i in T)

    def evaluate(n, y, check=False):
        first = [binomial(n, a) * binomial(y, nu) for a, nu in A]
        value = power(Z, n)*power(T, y)
        last = [binomial(y, b) * value for b in B]
        if check:
            for b, f in zip(B, last, strict=True):
                small = sum(c * binomial(nu, b) * power(dZ, a) *
                            power(dT, tuple(i-j for i, j in zip(nu, b, strict=True)))
                            for (a, nu), c in zip(A, first, strict=True) if c and binomial(nu, b))
                assert (f - power(T, b)*small) % ell**(D-sum(b)) == 0
        return first, last

    # A nonzero minor after reduction modulo a prime certifies rational full rank.
    p = 65521
    columns = [evaluate(x, y, i % 47 == 0) for i, (x, y) in enumerate(points)]
    assert rank((a for a, _ in columns), p) == len(A)
    columns += [evaluate((x[0]+1, *x[1:]), y) for x, y in points]
    assert rank((a+b for a, b in columns), p) == len(A)+len(B)
    return len(points), len(A), len(A)+len(B)


def main():
    print("R and distinct frequencies of the square:", [(R, weights(R)) for R in (2, 5, 10, 18)])
    for k, r, q in [(1, 2, 2), (1, 3, 3), (2, 2, 2), (2, 2, 3)]:
        print((k, r, q), "grid size, polynomial and joint ranks:", grid(k, r, q))
    print("Ramanujan coefficients, grid ranks and local expansion checks passed.")


if __name__ == "__main__":
    main()
