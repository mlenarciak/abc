#!/usr/bin/env python3
"""Exact arithmetic checks for the nominal-degree note. Python 3 stdlib."""
from fractions import Fraction as F
from math import gcd, factorial, isqrt, prod


def harmonic(j):
    return sum((F(1, i) for i in range(2, j + 1)), F(0))


def count_bounds():
    # log 2 has the rapidly converging series 2 atanh(1/3).
    def log_two_upper(k=16):
        t = F(1, 3)
        return 2 * (sum(t**(2*i+1) / (2*i+1) for i in range(k))
                    + t**(2*k+1) / (2*k+1) / (1-t*t))
    def exp_floor(x, n):
        y = F(x)/n
        return (1+y+y*y/2)**n
    assert 1 + harmonic(127) - 7*log_two_upper() > F('.573')
    assert exp_floor('.573', 4) * F('.565') >= 1
    assert exp_floor('.165', 4) * F('.848') >= 1
    assert exp_floor('1.333', 16) * F('.1495') >= F('.565')
    assert exp_floor(F(7,6), 16) * F('.1763') >= F('.565')
    assert exp_floor('1.885', 32) * (1-F('.848')) >= 1
    assert F('1.334') + F('.1495') == F('1.4835')
    assert F('1.4835') + F('.1763') * (F('1.885')-F('.848')) <= F('1.6665')
    assert 3 * F('1.6665') < 5
    assert F(4,3) - F('1.168') - F('.165') >= F(1,10000)
    assert F('1.168') - F('1.167') >= F(1,10000)
    # Directly enumerate truncated geometric sums for small toy boxes.
    # Take integer slot sizes j, in units of log(2), so q_j=2^(-j^2).
    checked = 0
    for nmax in (1, 3, 5, 25):
        pmf = {0: F(1)}
        for j in range(1, 8):
            new = {}
            for y, t in pmf.items():
                for m in range(nmax+1):
                    w = y + j*m
                    new[w] = new.get(w, 0) + t * F(1, 2**(j*j*m))
            pmf = new
            total = sum(pmf.values())
            for b in (-8, -3, -1, 0, 1, 2, 4, 7, 11, 20, 34, 57, 91):
                z = sum(v * (w-b) for w,v in pmf.items() if w>b)
                assert z*log_two_upper() <= total * j * F(2)**(-b)
                checked += 1
    print("PASS  finite geometric boxes,", checked, "exact comparisons, analytic margins")


def arithmetic():
    # Nominal and actual degree comparisons at several finite scales.
    checked = 0
    for s in (10**4, 10**10):
        for T in (s**4, s**4+31, s**6+2, s**6+3):
            for tau in (F(1,s),):
                rho = tau/s
                J = int(rho*T)
                d = 2*tau
                for eps in (F(1, 8), F(20, 881), F(1, 1000)):
                    rate = 1 - F(4,3)*eps
                    U = int(rate*T)
                    w = d + F(T-U, U)
                    assert 0 < d <= w <= F(1,2)
                    assert 3*J+1 <= tau*T <= 2*tau*U
                    assert F(4,5)*T <= U <= T
                    assert s*(6+rho*T) <= 2*d*U
                    assert F(1,2)*rate*T - 6 >= (F(1,2)-d)*U
                    for e in range(1, 81):
                        q = max(0, int(U*(F(e-1,2)-2*d*e)))
                        assert q <= max(0,F(e-1,2)*rate*T-e*s*(6+rho*T))
                        left = max(0,q-3*J)
                        assert left >= U*(F(e-1,2)-6*tau*e)
                    for K in (0,1,7,10**18+3):
                        bump = K*(w-d)/(F(1,2)+d)
                        Kp = K - ((-bump)//1)
                        assert K <= Kp <= 2*K and T*K <= U*Kp
                        for ka in (0,K//3, K//2, K):
                            rhs = K*T - (F(1,2)-d)*(K-ka)*U
                            actual = Kp*U-(F(1,2)-d)*(Kp-ka)*U
                            assert rhs <= actual <= rhs + U
                            checked += 1
                    h = F(8,3)*eps+2*F(1,s)+56*tau
                    deficit = h / rate
                    assert U*deficit >= 2*(T-U)+(53*tau+2*F(1,s))*T
    assert F(20,881) * (41 + F('3.073')) >= 1
    assert F(1,16) - (F(8,3)+F(4,3*16))*F(20,881) == F(1,14096) > F(58,10**10)
    print("PASS  shifted degree and extraction,", checked, "checks, log s at least 41")


def tower_bounds():
    # log(x) for x>1 from the positive atanh series and a geometric remainder.
    def bounds(x, k=18):
        t = F(x-1, x+1)
        lo = 2*sum(t**(2*i+1)/(2*i+1) for i in range(k))
        return lo, lo + 2*t**(2*k+1)/(2*k+1)/(1-t*t)
    a, b = bounds(F(2))
    c, d = bounds(F(5, 4))
    ten_lo, ten_hi = 3*a+c, 3*b+d
    assert F('2.30258') < ten_lo < ten_hi < F('2.30259')
    assert 31*ten_hi + 3*b < F('73.5')
    assert 31*ten_lo + c + 2*a > 72 + b
    assert 3*a - F(1,64) > F('2.05')
    assert 145*10**30 < F('2.05') * 8*10**31
    assert 3*5*10**31 < 2*10**32
    assert factorial(17) == 355687428096000
    assert 23**15 > 2*326250*factorial(17)
    assert F('3.073') - F(4,3) - F(1,15000) == F('1.7396')
    assert 58*15000*3 == 8*326250
    for q, t, n in [(8,F(23),38), (16,F('40.93'),66), (64,F('168.93'),266),
                    (128,F('339.60'),532)]:
        assert F(8,3)*q <= t + F('1.7396')
        upper = max(t,F('23.026')) + F(1,10000)
        lower = max(10*ten_lo, F(8,3)*q + F(4,3) - F('3.073'))
        # Compare *before* rounding the index. Neither the tower nor k is evaluated.
        assert 54*upper + F('73.5') <= 50*n*a
        assert 50*(n-1)*b < 54*lower + 72
        print("PASS  eta=1/%d, t=%s, least tower index %d" % (q,t,n))
    assert F(64,3)*16 <= F('339.6') + F('1.7395')
    assert F(64,3) > 10
    assert F('1.7396') - F('1.7395') == F(1,10000)
    assert 2*b < 2


def quartics(n=180):
    # Reconstruct the radical from the cyclotomic factors.
    bound = isqrt(2*n**4)
    sieve = bytearray([1])*(bound+1)
    for p in range(2, isqrt(bound)+1):
        if sieve[p]:
            for j in range(p*p,bound+1,p):
                sieve[j] = 0
    primes = [i for i in range(2, bound+1) if sieve[i]]
    def factor(v):
        assert v > 0
        out = {}
        for p in primes:
            if p*p > v:
                break
            if v % p == 0:
                e = 0
                while v % p == 0:
                    e += 1
                    v //= p
                out[p] = e
        if v > 1:
            out[v] = 1
        return out
    all_pairs = odd_pairs = square_divisors = 0
    for r in range(2,n+1):
        for s in range(1,r):
            if gcd(r,s) != 1:
                continue
            g, v, f = r*s*(r-s)*(r+s), r*r+s*s, r**4+s**4
            assert g*v*f == r*s*(r**8-s**8)
            fg, fv, ff = factor(g), factor(v), factor(f)
            J = prod(fg)
            D = prod(p for p,e in ff.items() if e%2)
            Y = isqrt(f//D)
            assert D*Y*Y == f
            bases = set(factor(r*s))
            raw = prod(bases | set(ff))
            for y in range(1, isqrt(Y)+1):
                if Y % y:
                    continue
                for z in {y, Y//y}:
                    assert f % (z*z) == 0
                    assert z * raw <= prod(bases) * f
                    square_divisors += 1
            R = prod(set(fg) | set(fv) | set(ff))
            assert R*R <= 16*r**8*J**2*D
            all_pairs += 1
            if r%2 and s%2:
                assert R*R <= r**8*J**2*D
                odd_pairs += 1
    print("PASS  quartic comparison,", all_pairs, "primitive pairs including", odd_pairs, "odd pairs")
    print("PASS  direct kernel transfer,", square_divisors, "square divisors on the same pairs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so assertions check all inequalities")
    count_bounds()
    arithmetic()
    tower_bounds()
    quartics()
