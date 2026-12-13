"""Direct controls for the projective character inequality in Note 84."""

from collections import Counter
from math import gcd, isqrt

import numpy as np


def require(test, *args):
    if not test:
        raise ArithmeticError(args)


def is_prime(q):
    return q >= 2 and all(q % k for k in range(2, isqrt(q) + 1))


def divisors(n):
    return sorted({x for d in range(1, isqrt(n) + 1) if n % d == 0 for x in (d, n // d)})


def subgroup(q, m):
    # The m-th roots of unity and their full set of signs, using one generator.
    primes = [p for p in divisors(m) if is_prime(p)]
    for x in range(2, q):
        g = pow(x, (q - 1) // m, q)
        if all(pow(g, m // p, q) != 1 for p in primes):
            return g
    raise ArithmeticError((q, m))


def chi(q):
    signs = [-1] * q
    signs[0] = 0
    for x in range(1, q):
        signs[x * x % q] = 1
    return signs


def gram(q, m):
    g = subgroup(q, m)
    powers = [pow(g, j, q) for j in range(m)]
    signs = np.array(chi(q), dtype=np.int64)
    # P^1 with representatives (x,1) and (1,0). In split coordinates
    # the form on finite representatives gives x+y.
    mat = np.ones((q + 1, q + 1), dtype=np.int64)
    x = np.arange(q)
    mat[:q, :q] = signs[(x[:, None] + x[None, :]) % q]
    mat[q, q] = 0
    require(np.array_equal(mat @ mat.T, q * np.eye(q + 1, dtype=np.int64)), q)
    s = signs[(1 + g) % q]
    d = signs[2]
    block = mat[np.ix_(powers, powers)]
    require(np.array_equal(block, s + (d - s) * np.eye(m, dtype=np.int64)), q, m)
    weights = np.zeros(q + 1, dtype=np.int64)
    weights[powers] = 1
    weights[[0, q]] = s
    out = mat @ weights
    require(np.all(out[powers] == (m + 1) * s + d), q, m)
    require(np.all(out[[0, q]] == m + s), q, m)
    require(out @ out == q * (m + 2), q, m)
    require(q * (m + 2) >= m**3 + 2 * (m - 1)**2)
    return (q + 1)**2


def main():
    # The congruence q = 1 mod 4 is used in rounding. At q=7, m=3
    # the character condition holds and q<m^2.
    require(gram(7, 3) == 64)
    require(7 < 3**2)
    counts = Counter()
    seen = set()
    for q in range(5, 5001, 4):
        if not is_prime(q):
            continue
        signs = chi(q)
        for m in divisors(q - 1):
            if m < 3 or gcd(m, 2) != 1:
                continue
            counts["orders"] += 1
            g = subgroup(q, m)
            s = signs[(1 + g) % q]
            if any(signs[(1 + pow(g, j, q)) % q] != s for j in range(2, m)):
                continue
            require(abs(s) == 1 and q >= m * m, q, m)
            require(q * (m + 2) >= m**3 + 2 * (m - 1)**2)
            counts["matched" if s == signs[2] else "opposite"] += 1
            seen.add((q, m))
            if q <= 281:
                counts["Gram entries"] += gram(q, m)
    require({(13, 3), (41, 5), (61, 5), (281, 5)} <= seen)
    for k in ("orders", "matched", "opposite", "Gram entries"):
        print(k, counts[k])
    print("Both diagonal signs and the q=7 rounding control passed")


if __name__ == "__main__":
    main()
