"""Exact controls for rational-primes-below-primitive-divisors.tex."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def centers(a, q, length):
    return {q * i for i in range(length)} | {a + q * i for i in range(2 * length - 1)}


def sumset(S, T):
    return {s + t for s in S for t in T}


def weights(T):
    w = {}
    for u, t in product(T, T):
        w[t - u] = w.get(t - u, 0) + 1
    assert sum(w.values()) == len(T) ** 2
    return w


def progressions():
    num = 0
    for a, q, length in product(range(1, 16), range(1, 13), range(1, 13)):
        T = centers(a, q, length)
        Y = a + q * (length - 1)
        w = weights(T)
        assert len(T) <= 3 * length and max(T) <= 2 * Y
        assert len(sumset(T, T)) <= 12 * length
        for j in range(length):
            m = a + q * j
            assert 3 * w[m] >= 3 * length >= len(T)
            num += 1
    return num


def rank(columns, n):
    p = 1000000007
    pivots = {}
    for v in columns:
        v = [x % p for x in v]
        for j in range(n):
            if v[j] == 0:
                continue
            if j in pivots:
                h = v[j]
                v[j:] = [(a - h * b) % p for a, b in zip(v[j:], pivots[j])]
                continue
            inv = pow(v[j], -1, p)
            pivots[j] = [a * inv % p for a in v[j:]]
            break
        if len(pivots) == n:
            break
    return len(pivots)


def signed_grid(T, sign, e, D, A):
    # Rows for one toric generator and an optional additive coordinate.
    C = {(s + sign * i, e * s) for i in range(2) for s in T}
    rows = [
        (u, t, h, i)
        for u, t in sorted(C)
        for h in range(1 + e * (D - 1))
        for i in range(D)
        if h + A * i < D
    ]

    def columns():
        for c, j in product(range(len(rows) + 1), range(1 + e * 2 * D)):
            yield [
                (
                    comb(j, h) * t ** (j - h) * comb(c, i) * pow(5, c * u, 1000000007)
                    if j >= h
                    else 0
                )
                for u, t, h, i in rows
            ]

    assert rank(columns(), len(rows)) == len(rows)
    return len(rows)


def progression_weights():
    # The weights n/phi(n) and the finite Euler product in (8).
    # B[n] are integer weights so the order of summation can be checked exactly.
    end = 1152
    primes = [p for p in range(2, end + 1) if all(p % q for q in range(2, p))]
    factors = {n: [p for p in primes if n % p == 0] for n in range(1, end + 1)}
    phi = {n: n * prod((p - 1) for p in S) // prod(S) for n, S in factors.items()}
    squarefree = [q for q in factors if prod(factors[q]) == q]
    for n in factors:
        assert Fraction(n, phi[n]) == sum(
            Fraction(1, phi[q]) for q in squarefree if n % q == 0
        )
    count = 0
    for d in range(1, 8):
        for q in squarefree:
            roots = {
                a for f in range(1, d + 1) for a in range(q) if pow(a, f, q) == 1 % q
            }
            assert len(roots) <= d * d ** len(factors[q])
            count += 1
    # Exercise the Euler expansion for the rational test weights R(p)=D/p.
    for m in range(1, 9):
        S = primes[:m]
        for D in (1, 2, 6, 12):
            rhs = prod(1 + Fraction(D, p * (p - 1)) for p in S)
            lhs = sum(
                Fraction(D**j, prod(p * (p - 1) for p in T))
                for j in range(m + 1)
                for T in combinations(S, j)
            )
            assert lhs == rhs
    for N in (1, 3, 6, 25, 64, 200, 576):
        B = {n: (n**3 + 1) % 127 for n in range(N + 1, 2 * N + 1)}
        assert sum(Fraction(n * b, phi[n]) for n, b in B.items()) == sum(
            Fraction(1, phi[q]) * sum(b for n, b in B.items() if n % q == 0)
            for q in squarefree
            if q <= 2 * N
        )
    return end, count


def ramified(p, A, sgn, R):
    # Work in Z[sqrt(p)] modulo p^(R+2) at the ramified prime,
    # including p=2. Here the uniformizer is pi=sqrt(p). A truncated
    # Teichmueller lift times 1+pi^A has primitive depth exactly A.
    m = p ** (R + 2)
    one = (1, 0)
    zero = (0, 0)

    def mul(x, y):
        return ((x[0] * y[0] + p * x[1] * y[1]) % m, (x[0] * y[1] + x[1] * y[0]) % m)

    def scale(x, k):
        return (x[0] * k % m, x[1] * k % m)

    def add(x, y):
        return ((x[0] + y[0]) % m, (x[1] + y[1]) % m)

    def power(x, n):
        z = one
        while n:
            if n % 2:
                z = mul(z, x)
            n //= 2
            x = mul(x, x)
        return z

    def at_least(x, d):
        return x[0] % p ** ((d + 1) // 2) == 0 and x[1] % p ** (d // 2) == 0

    def sharp(x):
        return at_least(x, A) and not at_least(x, A + 1)

    teich = pow(1 if p == 2 else 2, p ** (R + 2), m)
    n = next(j for j in range(1, p) if pow(teich, j, p) == 1)
    assert pow(teich, n, m) == 1
    alpha = scale(add(one, power((0, 1), A)), teich)
    sigma = (alpha[0], sgn * alpha[1] % m)
    inv = scale((sigma[0], -sigma[1]), pow(sigma[0] ** 2 - p * sigma[1] ** 2, -1, m))
    assert mul(sigma, inv) == one
    lam = add(mul(power(alpha, p), inv), (-1, 0))
    assert sharp(lam) and sharp(add(power(alpha, n), (-1, 0)))
    s = 2
    source = mul(power(alpha, s), sigma)
    target = power(alpha, s + p)
    count = 0
    for c, eta in [(0, 2), (4, 7), (9, 2), (11, 11)]:

        def entry(th, i, y, t, c=c, eta=eta):
            k = 0 if eta < th else comb(eta, th) * t ** (eta - th) * comb(c, i)
            return scale(power(y, c), k)

        for th, mu in product(range(R), repeat=2):
            u = R - th - A * mu
            if u <= 0:
                continue
            value = zero
            for j in range(u):
                for v in range((u - j + A - 1) // A):
                    # Binomial product in the basis at the source.
                    for k in range(v + 1):
                        coef = (
                            comb(mu, v - k) * comb(mu + k, mu) * comb(th + j, j) * p**j
                        )
                        if coef:
                            assert th + j + A * (mu + k) < R
                            term = entry(th + j, mu + k, source, s)
                            value = add(value, scale(mul(term, power(lam, v)), coef))
            assert at_least(add(entry(th, mu, target, s + p), scale(value, -1)), u)
            count += 1
    return count


if __name__ == "__main__":
    print("PASS", progressions(), "progression incidences")
    print("PASS totient weights and root-class counts", progression_weights())
    dims = [
        signed_grid(T, s, e, 3, a)
        for T, s, e, a in product(
            [centers(1, 2, 2), centers(2, 3, 2), centers(2, 2, 3)],
            (-1, 1),
            (0, 1),
            (1, 3),
        )
    ]
    print("PASS", len(dims), "full ranks (row counts", min(dims), "to", max(dims), ")")
    print(
        "PASS",
        sum(
            ramified(p, A, s, 7)
            for p, A, s in product((2, 3, 5, 7, 11), (1, 2, 3, 4), (-1, 1))
        ),
        "ramified row operations",
    )
