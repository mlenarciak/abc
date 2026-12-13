"""Exact finite checks for Rational values of algebraic series on two scales.

Use the subsystem with h=(1+X)^alpha stable under differentiation,
at alpha=1/2,1/3,2/5. For Phi=(1+X+T)^alpha,
h0=h and h1=alpha*h/(1+X). No rational value of Phi is assumed.
The arithmetic controls are finite linear algebra, not a proof of
the asymptotic rationality assertion.
"""

from fractions import Fraction as F
from math import gcd, lcm, prod


def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p


def convolution(p, r):
    ans = [0] * (len(p) + len(r) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            ans[i + j] += a * b
    return trim(ans)


def evaluate(p, x):
    # A nonzero value modulo this prime certifies nonzero over Q.
    prime = 1_000_000_007
    reduce = lambda a: a.numerator * pow(a.denominator, -1, prime) % prime
    y, z = 0, reduce(x)
    for a in reversed(p):
        y = (y * z + reduce(a)) % prime
    return y


def primitive(p):
    den = lcm(*(x.denominator for x in p))
    v = [int(x * den) for x in p]
    c = gcd(*v)
    assert c
    return [x // c for x in v]


def coeffs(alpha, k):
    v = [F(1)]
    for i in range(1, k + 1):
        v.append(v[-1] * (alpha + 1 - i) / i)
    return v


def falling(k, j):
    return prod(range(k - j + 1, k + 1))


def multiplier(alpha, roots):
    # Coefficient k in A(1+X)^alpha divided by binom(alpha,k),
    # multiplied by prod_{u=1}^d (alpha-k+u), is a polynomial
    # of degree <=d. Interpolate it at k=0,...,d.
    d = len(roots)
    a = []
    for k in range(d + 1):
        term = lambda j, k=k: (
            falling(k, j) * prod(alpha - k + u for u in range(j + 1, d + 1))
        )
        value = prod(k - r for r in roots)
        a.append(F(value - sum(b * term(j) for j, b in enumerate(a)), term(k)))
    return primitive(a)


def covariant(p, alpha, r):
    # (1+X)^r (d/dX-alpha/(1+X))^r p / r!.
    p = list(p)
    for t in range(r):
        dp = [i * c for i, c in enumerate(p)][1:]
        p = [
            F(((dp[i] if i < len(dp) else 0) + (i - alpha - t) * c), t + 1)
            for i, c in enumerate(p)
        ]
    return trim(p)


def det3(rows):
    a, b, c = rows
    return sum(
        a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3])
        for i in range(3)
    )


def test(alpha, q, m, nu):
    L, B = 54, 4
    n = 10 * L * m
    tau = 3 * n // 2
    K = [(tau - j * n) // m for j in range(2)]
    roots = [z for k in K for z in range(k - B - nu, k + B + nu + 1)]
    assert len(roots) < L // 2
    A = multiplier(alpha, roots)
    for _ in range(nu):
        A = convolution(A, [-1, q**m])
    assert len(A) - 1 <= L
    top = max(K) + B + 1
    # Use one integer denominator for every Taylor coefficient.
    w = primitive(coeffs(alpha, top))
    full = convolution(A, w)
    P = [trim(full[: k + 1]) for k in K]
    x = F(1, q**m)
    for k, p in zip(K, P):
        assert len(p) - 1 <= k - B
        assert not any(full[k - B : k + B + 1])
    rows = []
    for r in range(nu + 3):
        den = alpha.denominator**r * prod(range(1, r + 1))

        def scaled_jet(p, val, r=r, den=den):
            a = [v * den for v in covariant(p, val, r)]
            assert all(v.denominator == 1 for v in a)
            return list(map(int, a))

        AJ = scaled_jet(A, F(0))
        jets = [scaled_jet(p, alpha) for p in P]
        for j, (k, p) in enumerate(zip(K, jets)):
            target = convolution(AJ, w)
            assert all(
                (p[i] if i < len(p) else 0) == target[i] for i in range(k + B - r + 1)
            )
            # Extra factor (1+X)^2 clears h1's row and one spare.
            assert len(p) + 1 <= k and j * n + k * m <= tau
        assert (len(AJ) + 1) * m + n <= tau
        if r < nu:
            for poly in jets + [AJ]:
                acc = 0
                for a in reversed(poly):
                    assert acc % q**m == 0
                    acc = acc // (q**m) + a
                assert acc == 0
        rows.append([evaluate(p, x) for p in jets] + [evaluate(AJ, x)])
    assert all(not any(row) for row in rows[:nu])
    assert det3(rows[nu : nu + 3]) % 1_000_000_007 != 0
    print(
        f"alpha={alpha} q={q} m={m} n={n} first full rank jets="
        f"{nu}..{nu + 2}, K={K}, gap={2 * B + 1}"
    )


def critical_values():
    """The finite-field controls stay away from wild ramification."""
    good = 0
    collisions = 0
    for p in (13, 17, 29, 61):
        for v in range(2, 12):
            for u in range(1, v):
                for a in range(1, p):
                    # G = a Z^u + Z^v. Critical points away from zero.
                    crit = [
                        x
                        for x in range(1, p)
                        if (u * a + v * pow(x, v - u, p)) % p == 0
                    ]
                    vals = {(a * x**u + x**v) % p for x in crit}
                    assert 0 not in vals
                    if gcd(u, v) == 1:
                        assert len(vals) == len(crit)
                        good += len(crit)
                    elif len(vals) < len(crit):
                        collisions += 1
    assert good > 100 and collisions > 0
    print("Nonzero critical points", good, "noncoprime collision examples", collisions)


def families():
    count = 0
    for q in (2, 6, 29):
        for k in range(2, 12):
            for n in range(1, 16):
                # Variable terms and a signed shift of the exponent line.
                a, c, e = F(-3, 5), F(5, 7), F(-11, 3)
                for shift in (-1, 0, 3):
                    m = k * n + shift
                    b = F(q) ** shift * e * (a / c) ** k
                    w = a / (c * q**n)
                    assert c * w + e * w**k == a / q**n + b / q**m
                    count += 1
                # (Y-1)^k + q^(-1) at Y = 1 + q^(-n).
                y = 1 + F(1, q**n)
                assert (y - 1) ** k + F(1, q) == F(1, q) + F(1, q ** (k * n))
                count += 1
    print("Two-term substitutions", count)


if __name__ == "__main__":
    for alpha, q, m in [(F(1, 2), 29, 1), (F(1, 3), 3, 3), (F(2, 5), 2, 5)]:
        for nu in range(3):
            test(alpha, q, m, nu)
    critical_values()
    families()
    print("PASS")
