"""Direct tests of the two changes of variables and the exact orders.

The first check factors small products by trial division. The higher
power checks use the integer factorization identity, without factoring
large images or assuming that their factors are squarefree.
"""
from math import gcd, isqrt, lcm, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def factors(n):
    assert n > 0
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = 1
    return f


def rad(n):
    return prod(factors(n))


def sf(n):
    return prod(p for p, e in factors(n).items() if e % 2)


def order(a, p):
    assert a % p != 0
    d = p - 1
    for q in factors(d):
        while d % q == 0 and pow(a, d // q, p) == 1:
            d //= q
    assert pow(a, d, p) == 1
    return d


def main_part(r, s, h):
    return (r ** (4 * h) + s ** (4 * h)) // 2


def marks(x, y):
    return x*x + y*y, (2*x*x + y*y) // 2, x*x + 2*y*y


def triple(r, s, h):
    assert r > s > 0 and gcd(r, s) == gcd(r*s, 6) == 1
    a, b = r**(2*h), s**(2*h)
    x, y, z = (a+b)//2, (a-b)//2, (r*s)**h
    assert y % 12 == 0 and x*x == y*y + z*z and gcd(y, z) == 1
    assert x+y == a and x-y == b and x*x - y*y == (r*s)**(2*h)
    assert marks(x, y)[0] == main_part(r, s, h)
    return x, y, z


def step(t, k, trial=False):
    X, Y, Z = t
    assert X*X == Y*Y + Z*Z and Y % 3 == 0 and gcd(Y, Z) == 1
    r, s = Y+Z, abs(Y-Z)
    x, y, z = triple(r, s, k)
    n = k*4
    cofactor, rem = divmod(r**n - s**n, r**4 - s**4)
    assert rem == 0 and 0 < cofactor <= k * r**(n-4)
    assert x*y == 2*X**2*Y*Z*cofactor and y % (2*Y*Z) == 0
    assert X <= x <= (2*X)**(2*k)
    assert X*X*r*s*cofactor <= 4*k*x*x
    if trial:
        D, d = rad(X*Y*Z), rad(x)*rad(y)*rad(z)
        assert X*X*d <= 4*k*x*x*D
        assert d <= D*cofactor*r*s
    return x, y, z


def examples():
    # The worked example has h = 9 and three different orders.
    x, y, z = triple(5, 1, 9)
    P, Q, R = marks(x, y)
    assert P == 73*313*390001*543097*1503418321
    assert factors(P) == {73: 1, 313: 1, 390001: 1, 543097: 1, 1503418321: 1}
    selected = (313, 390001, 73)
    assert [order(5, p) for p in selected] == [8, 24, 72]
    for v, p in ((Q, 11867), (R, 43)):
        assert factors(p) == {p: 1} and v % p == 0 and v % (p*p) != 0
    print("Example x,y,z", x, y, z, "orders 8,24,72 at 313,390001,73")

    # Exact support by trial division for a separate list of exponents.
    count = 0
    for r in range(5, 20, 2):
        for s in range(1, r, 2):
            if gcd(r, s) != 1 or gcd(r*s, 6) != 1:
                continue
            for i, j in ((0, 0), (1, 0), (0, 1)):
                x, y, z = triple(r, s, 2**i*3**j)
                P, Q, R = marks(x, y)
                assert gcd(P*Q, R) == gcd(P, Q) == 1
                found = {order(r*pow(s, -1, p) % p, p)
                         for p, e in factors(P).items() if e % 2}
                assert found == {2**(i+3)*3**l for l in range(j+1)}
                for v, c in ((Q, 11), (R, 19)):
                    ps = [p for p, e in factors(v).items() if e % 2]
                    assert ps and all(p % 24 in (1, c) for p in ps)
                B, L = 1, 1
                while (r*r-s*s) % (2*lcm(L, B+1)) == 0:
                    B += 1
                    L = lcm(L, B)
                assert y % L == 0
                A, C, D = sf(P), sf(Q), sf(R)
                assert A > (B+1)**(2*(j+1))
                assert min(C, D) > (B+1)**2
                assert A*C*D > (B+1)**(2*(j+3))
                count += 1
    print("Factored examples with exact order and residue conditions", count)


def tests():
    seeds = []
    for m in range(2, 20):
        for n in range(1, m):
            if gcd(m, n) > 1 or (m-n) % 2 == 0:
                continue
            a, b = m*m-n*n, 2*m*n
            y, z = (a, b) if a % 3 == 0 else (b, a)
            seeds.append((m*m+n*n, y, z))
    count = 0
    for t in seeds:
        for k in (1, 2):
            if k == 1 or t[0] <= 65:
                step(t, k, trial=True)
                count += 1
    print("Single changes with exact radical cost", count)
    count = 0
    for B in range(1, 9):
        L = lcm(*range(1, B+1))
        for m in range(1, B+1):
            assert all(pow(a, 2*L, m) == pow(a, L, m) for a in range(m))
        for t in seeds[:12 if B < 7 else 2]:
            t1 = step(t, L)
            assert (2*t1[1]*t1[2]) % L == 0
            for k in (1, 2, 3):
                x, y, z = step(t1, k)
                r = t1[1]+t1[2]
                s = abs(t1[1]-t1[2])
                assert (r*r-s*s) % (2*L) == 0
                assert y % L == 0
                P, Q, R = marks(x, y)
                assert gcd((P % L)*(Q % L)*(R % L), L) == 1
                assert all(isqrt(w)**2 != w for w in (P, Q, R))
                count += 1
    print("Two-step congruence checks through cutoff 8", count)
    count = 0
    for a in range(2, 501):
        for b in range(1, a):
            d = a**4 - a*a*b*b + b**4
            assert isqrt(d)**2 != d
            assert (a*a+b*b)*d == a**6+b**6
            count += 1
    print("Quartic exclusions for 0 < b < a <= 500", count)


def test_grid(limit=250_000):
    squarefree = bytearray([1])*(limit+1)
    for i in range(2, isqrt(limit)+1):
        for j in range(i*i, limit+1, i*i):
            squarefree[j] = 0
    primes = [p for p in range(3, isqrt(limit)+2, 2) if factors(p) == {p: 1}]
    checks, record = 0, (0, 0)
    for d in range(9, limit+1, 8):
        if not squarefree[d]:
            continue
        q = next(q for q in primes if pow(d, (q-1)//2, q) != 1)
        assert d > q*q
        if record[0] < q:
            record = (q, d)
        checks += 1
    print("Quadratic grid bound through", limit, "cases", checks, "record (q,d)", record)


if __name__ == "__main__":
    examples()
    tests()
    test_grid()
    print("PASS")
