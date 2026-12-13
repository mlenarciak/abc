"""Exact finite checks for Algebraic equations at a common place.
The test cubic Y^3-Y=T+Z has a Q-valued endpoint at T=-1/1000,Z=1/10.
The intermediate cubic has Galois group S_3. Labels and jets are exact.
"""

from fractions import Fraction as Q
from functools import reduce
from itertools import permutations, product
from math import comb, gcd, prod

from sparse_power_saving import resultant_up_to_sign


def finite_paths(d, sets):
    identity = tuple(range(d))
    perms = list(permutations(identity))
    states = {(identity, ())}
    for allowed in sets:
        out = set()
        assert 0 in allowed
        for p, path in states:
            for q in perms:
                if {p[i] for i in allowed} == {q[i] for i in allowed}:
                    h = q.index(p[0])
                    assert h in allowed
                    out.add((q, path + (h,)))
        states = out
    paths = {h for p, h in states if p[0] == 0}
    count = prod(map(len, sets))
    assert count > 1 and len(paths) < count
    assert not any(sum(i != 0 for i in h) == 1 for h in paths)
    print(f"PASS d={d} blocks={len(sets)} labels={len(paths)}/{count}")


class E:
    """Q[a,D] with a^3=a+1/10, D^2=373/100, basis 1,a,a²,D,aD,a²D."""

    def __init__(self, x=0):
        self.v = (
            x.v
            if isinstance(x, E)
            else tuple(map(Q, x))
            if isinstance(x, (tuple, list))
            else (Q(x),) * 1 + (Q(0),) * 5
        )

    def __eq__(self, x):
        return self.v == E(x).v

    def __neg__(self):
        return E(tuple(-t for t in self.v))

    def __add__(self, x):
        return E(tuple(a + b for a, b in zip(self.v, E(x).v)))

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-E(x))

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        r = [Q(0)] * 6
        for i, s in enumerate(self.v):
            if not s:
                continue
            for j, t in enumerate(E(x).v):
                if not t:
                    continue
                q = i // 3 + j // 3
                p = i % 3 + j % 3
                v = s * t * (Q(373, 100) if q == 2 else 1)
                k = 3 * (q % 2)
                if p >= 3:
                    r[k + p - 2] += v
                    r[k + p - 3] += v / 10
                else:
                    r[k + p] += v
        return E(r)

    __rmul__ = __mul__

    def __pow__(self, n):
        return reduce(lambda x, y: x * y, (self for _ in range(n)), E(1))

    def inverse(self):
        # Multiplication matrix, augmented with the coordinate vector of 1.
        a = [(self * b).v for b in basis]
        rows = [[a[j][i] for j in range(6)] + [Q(i == 0)] for i in range(6)]
        for col in range(6):
            row = next(i for i in range(col, 6) if rows[i][col])
            rows[row], rows[col] = rows[col], rows[row]
            rows[col] = [x / rows[col][col] for x in rows[col]]
            for i in range(6):
                if i != col:
                    rows[i] = [x - rows[i][col] * y for x, y in zip(rows[i], rows[col])]
        inv = E(tuple(row[-1] for row in rows))
        assert self * inv == 1
        return inv


basis = [E(tuple(int(i == j) for j in range(6))) for i in range(6)]
a, D = basis[1], basis[3]
z = Q(1, 10)
t = Q(-1, 1000)
y = Q(-1, 10)
assert y**3 - y == z + t
assert not any(
    (r := Q(sign, den)) ** 3 - r == z for sign in (-1, 1) for den in (1, 2, 5, 10)
)
assert D * D == Q(373, 100)
gap = D * (3 * a * a - 1).inverse()
alphas = [a, (-a + gap) * Q(1, 2), (-a - gap) * Q(1, 2)]
origin = [E(0), E(1), E(-1)]
assert all(x**3 - x == z for x in alphas)
assert all(alphas[i] != alphas[j] for i in range(3) for j in range(i))
assert all(x**3 - x == 0 for x in origin)


def automorphism(p):
    sign = (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
    images = [alphas[p[0]] ** (i % 3) * (sign * D) ** (i // 3) for i in range(6)]

    def apply(x):
        return sum((c * b for c, b in zip(E(x).v, images) if c), E(0))

    assert [apply(x) for x in alphas] == [alphas[j] for j in p]
    return apply


def square(u, n):
    return sum((u[j] * u[n - j] for j in range(len(u)) if 0 <= n - j < len(u)), E(0))


def implicit(root, order):
    """Solve (R(X)^3-R(X))−(root^3−root)=X by coefficient recursion."""
    r = [E(root)]
    inv = (3 * r[0] ** 2 - 1).inverse()
    for i in range(1, order + 1):
        err = sum((c * square(r, i - j) for j, c in enumerate(r)), E(0))
        r.append((int(i == 1) - err) * inv)
        actual = sum((c * square(r, i - j) for j, c in enumerate(r)), E(0)) - r[i]
        assert actual == int(i == 1)
    return [
        [E(j == 0) for j in range(order + 1)],
        r,
        [square(r, j) for j in range(order + 1)],
    ]


def evaluate(factors, u, v, r, s):
    return sum(
        (factors[i][j] * u[i][r] * v[j][s] for i, j in product(range(3), repeat=2)),
        E(0),
    )


def jet_test():
    factors = [
        [basis[(2 * i + j) % 6] + Q(1 + i, 5 + j) for j in range(3)] for i in range(3)
    ]
    order = 5
    middle = [implicit(x, order) for x in alphas]
    start = [implicit(x, order) for x in origin]
    end = implicit(y, order)
    labels = set()
    for p in permutations(range(3)):
        act = automorphism(p)
        transformed = [[act(c) for c in col] for col in factors]
        h, k = p.index(0), p[0]
        labels.add((h, k))
        for r in range(order + 1):
            for s in range(order - r + 1):
                # Coefficientwise Galois action on the formal Taylor series.
                assert act(evaluate(factors, middle[h], start[k], r, s)) == evaluate(
                    transformed, middle[0], start[k], r, s
                )
                # Independent action on mixed derivatives at the actual point.
                assert act(evaluate(factors, end, middle[0], r, s)) == evaluate(
                    transformed, end, middle[k], r, s
                )
    assert labels == {(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)}
    print(
        f"PASS cubic S3 jets: both centers through total order {order}, {len(labels)}/9 labels"
    )


def lattice_control():
    r, n = 4, 17
    c = ((-2, -1, -1, 0), (1, 3, 1, 1), (2, -1, 1, 0))
    assert all(sum(x) == 1 for x in zip(*c))
    count = 0
    sums = [0] * 3
    squares = [0] * 3
    for a0 in product(range(n + 1), repeat=r):
        if sum(a0) > n:
            continue
        count += 1
        for v, vec in enumerate(c):
            z0 = sum(x * y for x, y in zip(a0, vec))
            sums[v] += z0
            squares[v] += z0 * z0
    assert count == comb(n + r, r)
    for v, vec in enumerate(c):
        mu = Q(sum(vec), r + 1)
        assert Q(sums[v], count * n) == mu
        var = Q(squares[v], count * n * n) - mu * mu
        real_var = Q(
            (r + 1) * sum(y * y for y in vec) - sum(vec) ** 2, (r + 1) ** 2 * (r + 2)
        )
        assert var == real_var * Q(n + r + 1, n)
    assert sums[0] < 0
    print(f"PASS signed moments on {count} points")
    Dtot, r, places, C, delta = 9, 2, 4, 3, Q(1, 30)
    eps = Q(1, 1000)
    k = 1_000_000_000
    ell = k * r
    assert places * eps < delta / 4
    assert (Dtot - 1) * (1 + delta) ** r < Dtot
    assert 4 * ((Dtot - 1) * (1 + delta) ** r) ** 50 < Dtot**50
    assert Q(places * C * C) / (ell + 2) / eps**2 < Q(1, 4)
    print("PASS signed concentration and degree surplus parameters")


def discriminant(poly):
    # Reversing the Sylvester columns has no sign effect for degrees d,d-1.
    degree = len(poly) - 1
    derivative = [j * poly[j] for j in range(1, degree + 1)]
    sign = (-1) ** (degree * (degree - 1) // 2)
    result = sign * resultant_up_to_sign(poly, derivative) / poly[-1]
    assert result.denominator == 1
    return result.numerator


def cofactor_test():
    count = 0
    for degree, u, n in product(range(1, 6), range(-3, 4), range(1, 5)):
        f = 1 + 169 * 29 ** (2 * n)
        poly = [(j + 1) * u**2 - j * j - 1 for j in range(degree)] + [2 * u - 1]
        pulled = [0] * (2 * degree + 1)
        for j, c in enumerate(poly):
            pulled[2 * j] = c * f ** (degree - j)
        target = (
            (-4) ** degree
            * poly[-1]
            * f ** (degree * (2 * degree - 1))
            * poly[0]
            * discriminant(poly) ** 2
        )
        assert discriminant(pulled) == target
        count += 1
    print(f"PASS {count} discriminants after square substitution")

    # X+1 and X+t are coprime. Use each order of the quotient at X=29^n.
    count = 0
    for n in range(1, 21):
        x = 29**n
        f = 1 + 169 * x * x
        for d in (2, 5, 10, 17):
            if f % d:
                continue
            t = d * (x + 1) - x
            assert t != 1
            q, p = x + 1, x + t
            assert p == d * q and gcd(p, f * q) % d == 0
            big = f * q
            assert big == p * (f // d) and gcd(p, big) % d == 0
            count += 2
    print(f"PASS {count} divisor alternatives")


if __name__ == "__main__":
    finite_paths(3, [range(3)] * 2)
    finite_paths(3, [range(3)] * 5)
    finite_paths(4, [range(4)] * 3)
    finite_paths(4, [(0, 1), (0, 2, 3), (0, 1, 3), (0, 2)])
    jet_test()
    lattice_control()
    cofactor_test()
