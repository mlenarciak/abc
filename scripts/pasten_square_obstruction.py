"""Standard library replay of the exact Pasten-grid lower bound."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from random import Random

rng = Random(951627)


def ceildiv(x, y):
    return -((-x) // y)


def val(x, p):
    def order(n):
        k = 0
        while n % p == 0:
            k += 1
            n //= p
        return k
    assert x
    return order(x.numerator) - order(x.denominator)


def projective(coords):
    den = lcm(*(x.denominator for x in coords))
    integ = [int(x * den) for x in coords]
    return max(map(abs, integ)) // gcd(*integ)


def column_geometry(m, q, rs):
    D, K = (m+1)*q, (m+2)*q
    J = K - K % 2
    assert D <= J <= K and J % 2 == 0
    R, R0 = max(rs), min(rs)
    bounds = [(ceildiv(-J*r, 2*m*q), ceildiv(2*(K+m*q)-J*r, 2*m*q)-1)
              for r in rs]
    assert all(lo < hi for lo, hi in bounds)
    i0 = rs.index(R)
    X0 = bounds[i0][0]
    if R-R0 >= 2*m-2:
        i = rs.index(R0)
        X = bounds[i][1]
        assert X-X0 >= m+1
        return [(i0, X0), (i, X)], J
    if m % 2 == 0:
        i, j = [idx for idx, r in enumerate(rs) if r == R-m+2]
    else:
        i, j = rs.index(R-m+1), rs.index(R-m+2)
    X = min(bounds[i][1], bounds[j][1])
    assert X >= max(bounds[i][0], bounds[j][0])
    assert 2*(X-X0) >= m+1
    return [(i0, X0), (i, X), (j, X)], J


def check(m, q, lifts, ks, U, p, Q):
    V = U**2+1
    assert val(V, p) == 2 and (V-1) % Q**q == 0
    assert all((v-i) % m == 0 for i, v in enumerate(lifts))
    rs = [2*v-m*q*k for v, k in zip(lifts, ks)]
    selected, J = column_geometry(m, q, rs)
    if len(selected) == 3:
        assert (ks[selected[1][0]]-ks[selected[2][0]]) % 2 == 1
    units = [a for a in range(1, Q) if gcd(a, Q) == 1]
    pool = [1] if rng.randrange(2) else units
    star = rng.choice(pool)
    rho = [rng.choice(pool) for _ in ks]
    w = []
    for k, c in zip(ks, rho):
        d = rng.choice([u for u in units if u % p])
        num = (star*d * pow(c*pow(p, k, Q), -1, Q)) % Q
        while num % p == 0:
            num += Q
        w.append(F(num, d) * F(p)**k)
    assert [val(x, p) for x in w] == list(ks)
    assert all((c*x.numerator-star*x.denominator) % Q == 0
               for c, x in zip(rho, w))
    cols = []
    D, K = (m+1)*q, (m+2)*q
    for i, X in selected:
        x = X-J*ks[i]//2
        assert 0 <= m*q*x+J*lifts[i] < K+m*q
        col = F(V)**x * w[i]**J
        assert val(col, p) == 2*X
        cols.append(col)
    size = projective(cols)
    if len(cols) == 2:
        assert size >= p**(2*(m+1))
        return 0
    pair = projective(cols[1:])
    assert size >= pair * p**(m+1)
    t = max(star, *rho)
    assert F(pair**2) >= max(F(1), F(Q, 2*t*t))**J
    assert J >= D
    return 1


def main():
    totals = [0, 0]
    for q, U, p, Q in [(2, 7, 5, 7), (2, 38, 17, 19), (3, 378, 41, 3),
                        (3, 776, 73, 2), (5, 378, 41, 3)]:
        for m in range(2, 7):
            choices = [[v for v in range(-m*q, m*q+1)
                        if (v-i) % m == 0 and abs(2*v) <= m*q]
                       for i in range(m)]
            grids = list(product(*choices)) if m <= 4 else [
                [rng.choice(s) for s in choices] for _ in range(100)]
            for grid in grids:
                for mode in range(3):
                    if mode == 0:
                        ks = [(4*v+m*q)//(2*m*q) for v in grid]
                    elif mode == 1:
                        ks = [(2*v)//(m*q) for v in grid]
                    else:
                        ks = [rng.randrange(-2,3) for _ in grid]
                    totals[check(m, q, grid, ks, U, p, Q)] += 1
    counts = [0, 0]
    for m in range(2, 90):
        for q in range(2, 33):
            for shift in [-2*m-3, -m+1, 0, m, 2*m+7]:
                modulus = m if q % 2 else m*q
                rs = [2*i + modulus*((shift-2*i + modulus-1)//modulus)
                      for i in range(m)]
                selected, J = column_geometry(m, q, rs)
                counts[len(selected)-2] += 1
    assert min(totals+counts) > 0
    print("rational column tests (wide, paired)", totals)
    print("additional integer interval tests (wide, paired)", counts)


if __name__ == "__main__":
    main()
