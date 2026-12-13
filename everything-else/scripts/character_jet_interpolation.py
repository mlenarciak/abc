"""Modular ranks, signed monomial exponents and finite weight checks.

These small examples use dense boxes and their unimodular shears.
They are controls for individual assertions, not a proof of
asymptotic jet separation.
"""

from itertools import product
from math import comb, factorial, prod

P = 1000000007


def binomial(c, a):
    return comb(c, a) if c >= 0 else (-1) ** a * comb(a - c - 1, a)


def rank(columns, n):
    piv = {}
    for col in columns:
        v = [x % P for x in col]
        for j in range(n):
            if not v[j]:
                continue
            if j in piv:
                m = v[j]
                u = piv[j]
                v[j:] = [(a - m * b) % P for a, b in zip(v[j:], u[j:])]
                continue
            d = pow(v[j], -1, P)
            piv[j] = [a * d % P for a in v]
            break
        if len(piv) == n:
            break
    return len(piv)


def indices(a, D):
    return sorted(
        (
            u
            for u in product(*(range((D + w - 1) // w) for w in a))
            if sum(x * y for x, y in zip(a, u)) < D
        ),
        key=lambda u: (sum(x * y for x, y in zip(a, u)), u),
    )


def fiber_column(c, mu, m, z):
    t = prod(pow(x, y, P) for x, y in zip(z, c)) % P
    b = [prod(binomial(x, a) for x, a in zip(c, u)) % P for u in mu]
    return [v * pow(t, r, P) % P for v in b for r in range(m)]


def grid(a, D, m, h):
    mu = indices(a, D)
    n = m * len(mu)
    z = (2, 3, 5)[: len(a)]

    def points():
        for k in range(D + 1):
            for x in product(range(-k, k + 1), repeat=len(a)):
                if max(map(abs, x)) != k:
                    continue
                yield (x[0] + h * x[1], x[1] - h * (x[0] + h * x[1]), *x[2:])

    assert rank((fiber_column(c, mu, m, z) for c in points()), n) == n
    return n


def mul(a, b, D):
    return [sum(a[i] * b[j - i] for i in range(j + 1)) % P for j in range(D)]


def local_coordinate(z, m, r, w, D):
    # For Y=x/z^r-1 solve prod_j(x-z^j)=u^w in series mod u^D.
    # This checks that the leading coefficient is a nonzero scalar
    # at degree w at every branch of the progression.
    root = pow(z, r, P)
    deriv = root * prod((root - pow(z, j, P)) % P for j in range(m) if j != r) % P
    inv = pow(deriv, -1, P)
    y = [0] * D

    def rhs():
        f = [1] + [0] * (D - 1)
        for j in range(m):
            h = [(root - pow(z, j, P)) % P] + [root * c % P for c in y[1:]]
            f = mul(f, h, D)
        return f

    for i in range(1, D):
        y[i] = ((i == w) - rhs()[i]) * inv % P
    assert rhs() == [int(i == w) for i in range(D)]
    assert y[w] == inv and not any(y[:w])
    f = [1] + [0] * (D - 1)
    count = 0
    for j in range(1, D + 1):
        f = mul(f, y, D)
        assert not any(f[: w * j])
        if w * j < D:
            assert f[w * j] == pow(inv, j, P)
        count += 1
    return count


def size_bound():
    n = 0
    for t in range(1, 151):
        for m in range(1, 41):
            assert (t * (m - 1) + 1) * (2 * t) ** t < m * 12**t * factorial(t)
            n += 1
    return n


if __name__ == "__main__":
    sizes = [
        grid(a, D, m, h)
        for a in ((1, 1), (3, 1), (5, 2), (1, 1, 1), (3, 2, 1))
        for D in (3, 4)
        for m in (1, 2, 3)
        for h in (0, 2, 7)
    ]
    print(f"PASS {len(sizes)} full modular ranks ({min(sizes)} to {max(sizes)} rows)")
    n = sum(
        local_coordinate(z, m, r, w, 14)
        for z in (2, 3, 5)
        for m in range(1, 6)
        for r in range(m)
        for w in range(1, 5)
    )
    print(f"PASS {n} local power checks")
    print(f"PASS {size_bound()} weighted size checks")
