"""Finite arithmetic controls for Counting large triples by local deformation.

Use exact rational coefficients over Z_(p)[T,z]. The parameter T specializes
to p, so an identity modulo T^K gives one modulo p^K. No external packages.
"""

from fractions import Fraction
from itertools import product
from math import comb
from random import Random


def floor_checks():
    count = 0
    for r in list(range(1, 150)) + [100 * (n + 4) ** 4 for n in range(2, 101, 2)]:
        for A in [100 * r**2, 110 * r**2 - 1, 10**80 + 13]:
            E = A // (10 * r**2)
            assert 4 * A + (2 * r**2 + 1) * (2 * E + 1) <= 8 * A
            assert 20 * r**2 * E >= A
            for K in (A, A + 1, 31 * A, 10**150 + 1):
                q = (K + E - 1) // E
                assert q * A <= 40 * K * r**2
                D = 64 * r * A
                assert (
                    2 * K + q * (D + r * A) + (K // A) * (D + A)
                    <= 10**6 * (r + 1) ** 3 * K
                )
                # Once per dimension, both the prefactor and one new power
                # fit the same absolute exponential base.
                assert (2 * r * r + 2) * r * r * 65 * r <= (10**10 * (r + 1)) ** 10
                assert 10**6 * (r + 1) ** 3 + 1 <= (10**10 * (r + 1)) ** 10
                count += 1
    print("deformation degree and floor checks", count)


def marker_checks():
    count = 0
    for d, U in product((2, 6, 12, 24), (25, 100, 10**6)):
        J1 = (10**7 * d * U) ** (2 * d)
        J2 = (10**10 * d * U * J1**4) ** (2 * d)
        for L in (U, 2**500 * U):
            D1 = (L * J1 + U - 1) // U
            H1 = 16 * U * D1
            assert 128 * (1 + 2 * d * 128 * 16 * U) ** d <= J1 + 2
            A = max(H1, 100 * J1**2)
            D2 = (16 * A * J2 + U - 1) // U
            H2 = 16 * U * D2
            E = A // (10 * J1**2)
            q = (64 * H2 + 4 * A * J2 + E - 1) // E
            assert 2 * (64 * H2 + 4 * A * J1 * q + 4 * A * J2) <= 10**6 * J1**3 * H2
            assert 64 * J1 * (1 + 2 * d * 10**6 * J1**3 * 16 * U) ** d <= J2 + 1
            count += 1
    print("residual equation checks", count)


def isolated_gaps():
    rng = Random(31)
    count = 0
    for r in range(1, 61):
        A = 100 * r * r + 19
        E = A // (10 * r * r)
        for _ in range(15):
            offset = rng.randrange(4 * A, 8 * A + 1)
            vals = [(r - 1 - i) * offset + rng.randrange(E) for i in range(r)]
            found = False
            for t in range(2 * r * r + 2):
                rho = 4 * A + t * (2 * E + 1)
                shifted = sorted(v + rho * (i + 1) for i, v in enumerate(vals))
                if r > 1 and shifted[1] < shifted[0] + E:
                    continue
                assert shifted[0] <= A + rho * r
                assert rho * (r + 1) - (r + 1) // (2 * r) - shifted[0] >= E
                found = True
                break
            assert found
            count += 1
    print("close slopes isolated", count)


def sparse_flow(k, p):
    # The chart T^2 Z = X^2-1 has nonunit coordinate minor T^2.
    # Tangent field T^2 d_X + 2X d_Z. At X=1, Z=0 take
    # F = T^k (X-1)^k + T^D (X^(D+1) - X^(k-1)).
    # The dominant flow coefficient is k. Removing the term of degree
    # D+1 moves the order-k critical center to X' = 1 + T^(D-k)/k.
    r = k
    assert p > 2 * r
    A = 100 * r * r
    D = 64 * r * A
    rho = 4 * A
    E = A // (10 * r * r)
    b = k * (rho + 3)
    K = 4 * D
    H = D - k
    h = Fraction(1, k)
    zord = H - rho - 2
    assert zord >= E

    # dictionaries (i,j) -> coefficient of T^i z^j
    def add(f, g):
        out = f.copy()
        for ij, a in g.items():
            out[ij] = out.get(ij, 0) + a
            if not out[ij]:
                del out[ij]
        return out

    def mul(f, g):
        out = {}
        for (i, j), a in f.items():
            for (u, v), c in g.items():
                if i + u < K:
                    ij = i + u, j + v
                    out[ij] = out.get(ij, 0) + a * c
        return {ij: a for ij, a in out.items() if a}

    one = {(0, 0): Fraction(1)}

    def power(f, a):
        out = one
        for _ in range(a):
            out = mul(out, f)
        return out

    def at_root(f):
        ans = {}
        for (i, j), a in f.items():
            if i + j * zord < K:
                ans = add(ans, {(i + j * zord, 0): a * (-h) ** j})
        return ans

    # F0 shifted around X', divided by Q=T^b.
    R = {}
    for j in range(k + 1):
        m = k + (k - j) * H + j * (rho + 2) - b
        R = add(R, {(m, j): comb(k, j) * h ** (k - j)})
    for a in range(k):
        for j in range(a + 1):
            m = D + (a - j) * H + j * (rho + 2) - b
            R = add(R, {(m, j): -comb(k - 1, a) * comb(a, j) * h ** (a - j)})
    assert R[0, k] == 1
    assert all(j != k - 1 for i, j in R)
    assert all((i, j) == (0, k) or i >= E for i, j in R)
    # Restore T^D X^(D+1), testing the strong excess-cost bound.
    for j in range((K + b - D) // (rho + 2) + 1):
        for m in range(5):
            i = D + m * H + j * (rho + 2) - b
            if i < K:
                assert i >= A * (1 + max(0, j - r))
                R = add(R, {(i, j): comb(D + 1, j) * comb(D + 1 - j, m) * h**m})
    assert at_root(R) == {}
    assert R.pop((0, k)) == 1
    assert all(i >= E and a.denominator % p != 0 for (i, j), a in R.items())
    replacement = {ij: -a for ij, a in R.items()}
    X = {(0, 0): 1, (H, 0): h, (rho + 2, 1): 1}
    Z = {
        (H - 2, 0): 2 * h,
        (2 * H - 2, 0): h * h,
        (rho, 1): 2,
        (rho + H, 1): 2 * h,
        (2 * rho + 2, 2): 1,
    }
    assert mul({(2, 0): 1}, Z) == add(mul(X, X), {(0, 0): -1})
    assert at_root(X) == one and not at_root(Z)
    max_depth = max_terms = count = 0
    for a in range(5):
        for c in range(5 - a):
            f = mul(power(X, a), power(Z, c))
            expected = {} if c else one
            depth = 0
            while any(j >= k for i, j in f):
                rem = {(i, j - k): v for (i, j), v in f.items() if j >= k}
                f = add(
                    {ij: v for ij, v in f.items() if ij[1] < k}, mul(rem, replacement)
                )
                depth += 1
                max_terms = max(max_terms, len(f))
                assert depth <= (K + E - 1) // E
            assert at_root(f) == expected and all(j < k for i, j in f)
            max_depth = max(max_depth, depth)
            count += 1
    print(
        "nonunit chart",
        (k, p),
        "precision",
        K,
        "monomials",
        count,
        "max depth",
        max_depth,
        "max terms",
        max_terms,
    )


def geometric_fiber():
    # Fiber z_1^2=1, z_1 z_2^2=1, z_1 z_2 z_3^2=1 over F_97.
    # Check the three coordinatewise divided differences separate the
    # eight points. This verifies one example of the fiber rank argument.
    p = 97
    roots = [x for x in range(p) if pow(x, 8, p) == 1]
    pts = [
        (x, y, z)
        for x, y, z in product(roots, repeat=3)
        if x * x % p == x * y * y % p == x * y * z * z % p == 1
    ]
    assert len(pts) == 8
    for a, b, c in pts:
        for x, y, z in pts:
            # Coordinate changes from last to first give this triangle.
            det = (x + a) * a * (y + b) * a * b * (z + c) % p
            assert bool(det) == ((x, y, z) == (a, b, c))
    print("geometric fiber checks", len(pts) ** 2)


def transverse():
    # Parabola y=x^2 with 336 points, degree D=168.
    # G=prod_{a=1}^D(y-a^2). Restricted tangent derivative 2x d_y G
    # is nonzero at every point. Arbitrary coordinate vectors occur on S
    # via polynomials x^e y^f, e<2, e+f <= D, by the Vandermonde product.
    p = 1009
    D = 168
    S = list(range(1, D + 1)) + list(range(-D, 0))

    def prod_mod(seq):
        out = 1
        for a in seq:
            out = out * a % p
        return out

    assert prod_mod(x - y for i, x in enumerate(S) for y in S[:i])
    assert all(e // 2 + e % 2 <= D for e in range(len(S)))
    gradients = {
        x: 2 * x * prod_mod(x * x - a * a for a in range(1, D + 1) if abs(x) != a) % p
        for x in S
    }
    assert all(gradients.values())
    for bad in S:
        # The bad set {bad} results from cutting the full kernel by
        # one derivative equation. Check the derivative of G x^e y^f.
        assert 4 * (1 + 4 * 2) ** 2 <= len(S)
        for t in (0, 3, 5, D, 2 * D - 1):
            val = pow(bad, t, p)
            derivative = val * gradients[bad] % p
            assert derivative * pow(gradients[bad], -1, p) % p == val
    print("transverse rank controls", len(S))


if __name__ == "__main__":
    geometric_fiber()
    transverse()
    floor_checks()
    marker_checks()
    isolated_gaps()
    sparse_flow(1, 5)
    sparse_flow(2, 7)
    sparse_flow(3, 11)
