"""Arithmetic spot checks for The abc inequality and 120-degree triangles.

Only the Python standard library is needed. The loops are bounded tests.
They do not replace the proof in the paper. All comparisons use integers.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod


@lru_cache(maxsize=40000)
def factors(n):
    assert n > 0
    d = 2
    exponents = {}
    while d * d <= n:
        while n % d == 0:
            exponents[d] = exponents.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        exponents[n] = 1
    return exponents


def rad(*terms):
    return prod(set().union(*(factors(t) for t in terms)))


def sf(*terms):
    odd = set()
    for t in terms:
        odd.symmetric_difference_update(p for p, k in factors(t).items() if k % 2)
    return prod(odd)


def triangle(A, B, k):
    H = A + B
    assert A * A + A * B + B * B == k * k and gcd(A, B) == 1
    G = A * B * H
    J = (A - B) * (2 * A + B) * (A + 2 * B)
    assert J and not J % 2 and not G % 2
    assert J**2 + 27 * G**2 == 4 * k**6
    m, n = 27 * (G // 2)**2, (J // 2)**2
    assert gcd(k, 3 * G) == gcd(m, n) == 1
    assert gcd(J * J, 27 * G * G) == 4
    assert m + n == k**6 and m > 0 and n > 0
    D = rad(A, B, H)
    r = rad(3, G // 2, abs(J) // 2, k)
    assert G % 3 == 0
    assert r <= D * k**4
    assert 3 * H**2 * r <= 4 * k**6 * D
    assert k**6 <= (H**2)**3


def square(u, v):
    assert u > v > 0 and gcd(u, v) == 1
    A, B, H = v * (2*u + v), u**2 - v**2, u * (u + 2*v)
    k = u*u + u*v + v*v
    d = gcd(A, B)
    assert A + B == H and A*A + A*B + B*B == k*k
    assert gcd(d, u*v) == 1 and 3 % d == k % d == 0
    assert v % 3 or d == 1
    linear = u + v, 2*u + v, u + 2*v
    F = prod(linear)
    assert A * B * H == u * v * (u-v) * F
    assert (2 * H**2 - u * F) == u * (u+2*v) * v * (u-v)
    return A, B, H, k, d, linear


def general(u, v):
    A, B, H, k, d, linear = square(u, v)
    c = u + v
    assert H == c*c - v*v and 4*H >= d*c*c
    small = rad(A // d, B // d, H // d)
    big = rad(u, v, u-v, *linear)
    assert small == big
    assert small <= rad(u, v, c) * (u-v) * (2*u+v) * (u+2*v)
    assert small <= 4*c**3 * rad(u, v, c)
    assert c * small < (H // d)**2 * rad(u, v, c)
    assert c**3 * small < (H // d)**3 * rad(u, v, c)


def pyth(X, Y, Z, check_sf=True):
    assert X*X == Y*Y + Z*Z and gcd(Y, Z) == 1
    assert Y % 3 == 0 and Z % 3 != 0
    u, v = X**2, Y**2
    A, B, H, k, d, linear = square(u, v)
    R = rad(X, Y, Z)
    F = prod(linear)
    assert d == 1 and X**4 <= H <= 3 * X**4
    assert (F - 2*v**3) % X == (F - 2*u**3) % Y == (F - 18*u**3) % Z == 0
    assert gcd(F, R) == 2 and A*B*H == (X*Y*Z)**2 * F
    assert X**2 * F < 2 * H**2
    if check_sf:
        r = rad(*linear)
        D = rad(X, Y, Z, *linear)
        assert 2*D == R*r
        s = sf(*linear)
        h = isqrt(F // s)
        assert s*h*h == F and r <= s*h <= F
        assert r % s == r % rad(h) == (s*rad(h)) % r == 0
        cap = R*s*h
        assert cap**2 == R*R*F*s and D <= cap <= R*F
        weight = R*R*s
        assert X**10 * D**2 <= 18 * H**4 * weight
        assert H**4 * weight <= 9 * X**10 * (R*F)**2
        if X == 53 and Y == 45:
            assert Z == 28 and linear == (2*2417, 7643, 19**3)
            assert R*F == 19*cap == 2*19**2*D
            assert R == 11130 and D == 3906513012570
        if X == 5:
            assert (A, B, k, H) == (531, 544, 931, 1075)
            assert D == 1293870 and 2*D == cap == R*F
    return H, R, F


def reverse(a, b, r):
    c = a + b
    assert gcd(a, b) == 1 and r in (a, b) and (r + c) % 2 == 1
    X = c*c + r*r
    Y, Z = c*c - r*r, 2*c*r
    if Y % 3:
        Y, Z = Z, Y
    H, R, F = pyth(X, Y, Z, check_sf=(c <= 35))
    assert X*Y*Z == 2*X*(c+r)*a*b*c and (a*b*c) % 2 == 0
    D = rad(a, b, c)
    assert R <= X*(c+r)*D
    assert c*R < 2*X**2*D and c*R*F < 4*H**2*D
    assert c**8 <= H <= 48*c**8
    return H, R, F


def collision(primes, L):
    d, P = len(primes), prod(primes)
    mod = 1 << ((L**d).bit_length() - 1)
    assert mod <= L**d < 2*mod
    seen = {}
    for powers in product(range(L+1), repeat=d):
        n = prod(p**e for p, e in zip(primes, powers))
        rem = n % mod
        if rem not in seen:
            seen[rem] = n
            continue
        b, c = sorted([seen[rem], n])
        g = gcd(b, c)
        b, c = b // g, c // g
        a = c - b
        assert mod < c <= P**L and a % mod == 0
        assert gcd(a, b) == 1 and 2*P*a >= mod*rad(a, b, c)
        assert 4*P*c > L**d * rad(a, b, c)
        # No factorization of the resulting potentially enormous X, Y, Z needed.
        X = c*c + a*a
        Y, Z = c*c - a*a, 2*c*a
        if Y % 3:
            Y, Z = Z, Y
        A, B, H, k, dd, linear = square(X*X, Y*Y)
        upper_R = X*(c+a)*rad(a, b, c)
        assert H*H*16*P > L**d * upper_R * prod(linear)
        return
    raise AssertionError("pigeonhole failure")


if __name__ == "__main__":
    n = 0
    for A in range(1, 2001):
        for B in range(A, 2001):
            t = A*A + A*B + B*B
            k = isqrt(t)
            if k*k == t and gcd(A, B) == 1:
                triangle(A, B, k)
                n += 1
    print("Primitive triangles with 1 <= A <= B <= 2000", n)

    n = r = 0
    for c in range(2, 401):
        for b in range(1, c // 2 + 1):
            a = c - b
            if gcd(a, b) == 1:
                if a != b:
                    general(a, b)
                n += 1
                for s in {a, b}:
                    if (s + c) % 2:
                        reverse(a, b, s)
                        r += 1
    print("Coprime sums c <= 400, unordered (including 1+1)", n)
    print("All admissible distinct parity choices", r)

    n = 0
    for X in range(3, 6001, 2):
        for Y in range(3, X, 3):
            Z = isqrt(X*X - Y*Y)
            if X*X == Y*Y + Z*Z and gcd(Y, Z) == 1:
                pyth(X, Y, Z)
                n += 1
    print("All primitive Pythagorean triples with X <= 6000", n)

    for m in range(1, 100):
        t = 4**m
        X, Y, Z = t+1, t-1, 2**(m+1)
        assert X*X == Y*Y + Z*Z and gcd(Y,Z) == 1 and Y % 3 == 0
        A, B, H, k, d, linear = square(X*X, Y*Y)
        assert prod(linear) == 2*(t*t+1)*(9*t**4+14*t*t+9)
    for j in range(12):
        m = 3**j
        assert pow(4,m,3*m) == 1
    print("Explicit family m = 1,...,99 and 3-adic divisibility j = 0,...,11")

    for d in range(1,6):
        for L in range(2,7):
            collision([3,5,7,11,13][:d], L)
    print("Pigeonhole construction for 25 choices of d and L")

    for i in range(1,101):
        for j in range(1,53):
            e = Fraction(i,j)
            for s in (3,4,16):
                p = e / (s + (s-1)*e)
                assert p / (1+p) * s == e / (1+e)
            assert 16/(1+e)-6 == 10-16*e/(1+e)
    print("Exact rational exponent conversions for 5200 inputs per conversion")
    print("PASS")
