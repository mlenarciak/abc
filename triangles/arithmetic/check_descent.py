"""Independent arithmetic checks for the square-class note.

All operations are on Python integers. The local test here enumerates
quadratic residues directly instead of using Euler's criterion as in Lean.
Run without -O so that the identities and counts are checked.
"""

from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def square(n):
    return n >= 0 and isqrt(n)**2 == n


SHAPES = [(1, 1), (2, 1), (1, 2), (3, 3), (3, 1), (4, 2), (8, 1), (3, 4)]
DIVISORS = [d for d in range(1, 43) if 42 % d == 0]
EVEN_PRIMES = [5, 7, 11, 13, 17, 73, 83, 97, 193, 241]


def sf(n):
    assert n > 0
    d = 2
    while d*d <= n:
        while n % (d*d) == 0:
            n //= d*d
        d += 1
    return n


def local(A, B):
    squares = {i*i % 16 for i in range(16)}
    allowed = []
    for a, b, c in product(DIVISORS, repeat=3):
        if A*B % a or A*(A+B) % b or B*(A+B) % c or not square(a*b*c):
            continue
        def residues(x):
            return {x*t % 16 for t in squares}
        if any((x % 2 or d % 2) and (x-A*d) % 16 in residues(b)
               and (x+B*d) % 16 in residues(c)
               for x, d in product(residues(a), squares)):
            allowed.append((a, b, c))
    assert set(allowed) == {(1, 1, 1), (sf(A), sf(A*(A+B)), sf(A+B))}
    for a, b, c in allowed:
        if (a, b, c) != (1, 1, 1):
            assert square(A*c*b) and square(A*(A+B)*b) and square((A+B)*a*b)
    small = [(u, d) for u in range(1, 3*A) for d in range(1, u)
             if A*d*d < u*u and square(u*u-A*d*d) and square(u*u+B*d*d)]
    assert not small
    print((A, B), allowed, "no small points")


# The forms are sorted by the ratio of the two coefficients.
FORMS = [(1, -1), (1, 0), (2, 1), (1, 1), (1, 2), (0, 1)]


def det(i, j):
    a, b = FORMS[i]
    c, d = FORMS[j]
    return a*d-b*c


def four_cases():
    counts = {}
    for i, j, k, l in combinations(range(6), 4):
        A, B = det(i,j)*det(k,l), det(j,k)*det(i,l)
        counts[A, B] = counts.get((A, B), 0)+1
        assert (A, B) in SHAPES or (A, B) == (1, 3)
        for u, v in [(2,1), (3,1), (5,3), (17,2), (48,36)]:
            z = [a*u+b*v for a, b in FORMS]
            x = det(i,l)*det(k,l)*z[j]
            d = z[l]
            y, w = x-A*d, x+B*d
            assert y == det(j,l)*det(k,l)*z[i] > 0
            assert w == det(i,l)*det(j,l)*z[k] > 0
            assert x*y*w*d == (det(i,l)*det(j,l)*det(k,l))**2*z[i]*z[j]*z[k]*z[l]
            if (A, B) == (1, 3):
                assert x != 3*d
                assert (x+d)**2 - 8*y*d == (x-3*d)**2
                assert (x+d)**2 + y*d == x*w
    print("Gaps from the 15 choices", sorted(counts.items()))
    assert sum(counts.values()) == 15
    for a, b in product(range(-25,26), repeat=2):
        if a == b or a == -b:
            continue
        r = a+b
        f = (r*r+r*a+a*a)*(r*r+r*b+b*b)
        assert f == (a*b)**2 + 3*r**4 and not square(f)
    print("Signed cofactor identity checked on the box [-25,25]^2")


@lru_cache(None)
def ratios(p):
    assert p > 2 and all(p%d for d in range(2, isqrt(p)+1))
    residues = {i*i % p for i in range(p)}
    pairs = [(1,t) for t in residues] + [(0,1)]
    return residues, [(u,v) for u,v in pairs if (u-v) % p in residues]


def compatible(p, a, b, c):
    residues, pairs = ratios(p)
    def scaled(n, d):
        return n % p == 0 or (d % p != 0 and (n*d) % p in residues)
    return any(scaled(u+v,a) and scaled(2*u+v,b) and scaled(u+2*v,c)
               for u,v in pairs)


def sieve(odd):
    lo = (17, 11, 19) if odd else (73, 73, 73)
    target = (17, 59, 43) if odd else (313, 241, 457)
    M = prod(target)
    aa, bb, cc = lo
    pool = [(a,b,c)
            for a in range(aa, M//(bb*cc)+1, 24)
            for b in range(bb, M//(a*cc)+1, 24)
            for c in range(cc, M//(a*b)+1, 24)]
    counts = [len(pool)]
    if not odd:
        pool = [t for t in pool if not any(map(square, t))]
        counts.append(len(pool))
    for p in ([5,7] if odd else EVEN_PRIMES):
        pool = [(a,b,c) for a,b,c in pool
                if compatible(p, 2*a if odd else a, b if odd else 2*b, c)]
        counts.append(len(pool))
    assert pool == [target]
    assert counts[0] == (30 if odd else 21200)
    X,Y,Z = (5,3,4) if odd else (13,12,5)
    u,v = X*X, Y*Y
    assert u == v+Z*Z and Y%3 == 0 and gcd(Y,Z)==1
    factors = [u+v,2*u+v,u+2*v]
    assert sf(prod(factors)) == prod(factors) == 2*M
    factors[0 if odd else 1] //= 2
    assert tuple(factors) == target
    print("Odd Y" if odd else "Even Y", "counts", counts, "survivor", target, "minimum",2*M)


if __name__ == "__main__":
    for a, b in SHAPES:
        local(a, b)
    four_cases()
    sieve(True)
    sieve(False)
    print("PASS")
