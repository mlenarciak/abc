#!/usr/bin/env python3
"""Replay the numerical controls for Note 83 with standard Python."""

from math import gcd, isqrt


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def prime(p):
    """Trial division, used only at the explicitly small primes in these checks."""
    return p == 2 or (p > 2 and p % 2 == 1
                      and all(p % i for i in range(3, isqrt(p) + 1, 2)))


def square(n):
    return n >= 0 and isqrt(n)**2 == n


def jacobi(a, n):
    check(n > 0 and n % 2 == 1)
    sign = 1
    a %= n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def pell(u, n, modulus=None):
    """Return both coordinates of (u + sqrt(u² + 1))**n, optionally modulo modulus."""
    check(n >= 0 and (modulus is None or modulus > 0))
    N = u*u + 1

    def reduce_int(k):
        return k % modulus if modulus is not None else k

    a, b, c, d = 1, 0, u, 1
    while n:
        if n & 1:
            a, b = reduce_int(a*c + N*b*d), reduce_int(a*d + b*c)
        n //= 2
        if n:
            c, d = reduce_int(c*c + N*d*d), reduce_int(2*c*d)
    return a, b


def fundamental(d):
    """First negative Pell convergent. All controls here have negative norm."""
    a0 = isqrt(d)
    check(a0**2 != d)
    s, t, a = 0, 1, a0
    x, X, y, Y = 0, 1, 1, 0
    for _ in range(100000):
        x, X, y, Y = X, a*X+x, Y, a*Y+y
        norm = X*X-d*Y*Y
        if norm == -1:
            return X, Y
        check(norm != 1, d, X, Y)
        s = t*a - s
        check((d-s*s) % t == 0)
        t = (d-s*s)//t
        a = (a0+s)//t
    raise ArithmeticError("Unexpectedly long continued fraction")


def v_p(n, p):
    check(n > 0 and p >= 2)
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def test_recurrences():
    for m in range(3, 101, 2):
        if prime(m):
            for a in range(m):
                check(jacobi(a, m) % m == pow(a, (m-1)//2, m))
    count = 0
    for u in range(1, 25):
        N = u*u+1
        S = [0, 1]
        for j in range(2, 44):
            S.append(2*u*S[-1]+S[-2])
        for a in range(1, 44, 2):
            A, B = pell(u, a)
            check(B == S[a] and A*A-N*B*B == -1 and B % 4 == 1)
            check(pell(u, a, 97) == (A % 97, B % 97))
            for b in range(1, 44, 2):
                check(gcd(B, S[b]) == S[gcd(a, b)])
                if gcd(a, b) == 1:
                    check(jacobi(B, S[b]) == 1)
                    count += 1
            for p in (5, 13, 17, 29, 37, 41):
                if N % p:
                    continue
                check(B % p == a*pow(u, a-1, p) % p)
                check(v_p(B, p) == v_p(a, p))
                r = next(r for r in range(3, 1000, 2)
                         if gcd(r, a) == 1 and jacobi(r, p) == -1)
                check(jacobi(p*B, pell(u, r)[1]) == -1)
                check(not square(p*B))
    print("Coprime odd Jacobi pairs checked", count)


def check_external(name, u_mod, p, n, q, expected):
    """Check an actual valuation-one prime outside the original N."""
    check(prime(p) and prime(q) and p != q)
    check(n % 2 and n % p == 0)
    check((u_mod(p*p)**2+1) % (p*p) == 0)
    h = n // p
    P = p**v_p(n, p)
    u = u_mod(q*q)
    N = u*u+1
    check(N % q and q % 4 == 1)
    U_n, S_n = pell(u, n, q*q)
    check((U_n**2-N*S_n**2+1) % (q*q) == 0)
    check(S_n == expected*q and 0 < expected < q, name, S_n)
    check(pell(u, h, q)[1] != 0)
    check((q-jacobi(N, q)) % P == 0)
    check(q >= 4*P+1)
    u_p = u_mod(p*p)
    h_trace = pell(u_p, h, p*p)[0]
    check(pell(h_trace, p, p*p)[1] == p)
    print(name, "p =", p, "n =", n, "q =", q, "S_n mod q² =", expected, "* q")


def test_controls():
    # The prime factor 5 is retained in m for g=5, but removed for g=25.
    u = 13*29**3
    d = 2*80420113
    check(prime(80420113) and u*u+1 == d*25**2)
    check(fundamental(d) == (u, 25))
    for g in (5, 25):
        f = 25//g
        check(square(25*f) == (g == 25))
    check_external("Supported, retained square", lambda m: u % m,
                   5, 5, 1721, 193)

    # Prime-power index example, with an explicit split and nonsplit witness.
    check(fundamental(74) == (43, 5))
    check_external("Split", lambda m: 43 % m, 5, 5, 461, 228)
    check_external("Nonsplit at p² index", lambda m: 43 % m, 5, 25, 149, 2)
    check(jacobi(43*43+1, 149) == -1)
    check(pell(43, 5) == (2353725443, 5*461*23741))
    check(prime(23741))

    # Actual exponent progression. Only the size condition fails.
    p, j = 233, 4314
    b = 227+256*j
    check(b == 1104611)
    u_mod = lambda m: 13*pow(29, b, m) % m
    check((u_mod(p**3)**2+1) % p**3 == 5754634)
    check(5754634 % (p*p) == 0 and p**4 < 29**(3*3) and b > 3)
    check(p % 8 == 1 and jacobi(13, p) == jacobi(29, p) == 1)
    check(jacobi(3, p) == -1 and gcd(3, p) == 1)
    check_external("Progression, both symbols positive", u_mod,
                   p, p, 66173, 5233)
    check_external("Progression, nonsplit", u_mod,
                   p, 53*p, 24697, 408)

    # A size-qualified planted input. Its base replaces the power 29**b.
    base, p = 266705269, 3229937
    u, d = 13*base, 2*5*61*1889
    check(all(prime(r) for r in (base, 5, 61, 1889, p)))
    check(u*u+1 == d*p*p and p**4 >= base**3 and fundamental(d) == (u, p))
    check(p % 8 == 1 and jacobi(13, p) == jacobi(base, p) == 1)
    r, n = 11, 45*p
    check(gcd(n, r) == 1 and jacobi(r, p) == -1)
    S_r = pell(u, r)[1]
    S_n_mod = pell(u, n, S_r)[1]
    check(jacobi(S_n_mod, S_r) == 1 and jacobi(p*S_n_mod, S_r) == -1)
    check_external("Planted, both symbols positive", lambda m: u % m,
                   p, n, 290694329, 94410918)

    # Dropping fundamentality permits a prime removal and an integral parameter.
    check(prime(677) and 677**4 >= 679**3)
    check(fundamental(170) == (13, 1))
    check(pell(13, 3) == (13*679, 677))
    check(pell(1, 7) == (239, 169))
    print("Positive and negative field criteria, including nonfundamental controls, passed")


if __name__ == "__main__":
    test_recurrences()
    test_controls()
