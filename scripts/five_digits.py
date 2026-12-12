#!/usr/bin/env python3
"""Exact finite checks for the five-digit exponent bound in Note 109."""
from fractions import Fraction as Q
from itertools import product
from math import ceil, comb, factorial, prod
from random import Random


def constants():
    # K > 48, k/K^5 > 3.5 * 10^12, log q > 0.69.
    assert 10**21 > 35*10**11*49**5
    for n in range(1, 5):
        C, m, xi = (55, n+1, 3) if n < 4 else (80, 4, Q(1, 3))
        rank = (Q(99, 100)*35*10**11*xi /
                (Q(903, 100)*Q(1001, 1000)**7*factorial(m)*C**m*170**(4-n)))
        assert rank > (38, 39, 30, 128)[n-1] > factorial(n+1)
        assert Q(2, 100000)+Q(301 if n < 4 else 201, 17000) < Q(1, C)
        A = sum(Q(comb(n-1, j), factorial(j+1)) for j in range(n))
        B = sum(Q(comb(n-1, j), factorial(j+2)) for j in range(n))
        lower = 1-A/(9*48)-Q(301, 900)*B
        x = Q(1+Q(3, 48), 6)/Q(69, 100)
        y = Q(1001, 1000)*11/8160/Q(69, 100)
        z = Q(903, 100)*(1+Q(4, 8160))*(n+2)/(2*C)
        assert x < Q(257, 1000) and y < Q(2, 1000)
        assert z < Q(412 if n < 4 else 340, 1000)
        upper = x+3*y+z+Q(1, 1000)
        assert upper < Q(69 if n < 4 else 61, 100) < lower
        # Round outwards in the reported comparisons.
        print(f"n={n}: grid ratio > {int(rank)}, "
              f"ordinary < {ceil(1000*upper)}/1000, divisibility > {int(1000*lower)}/1000")


def choose(u, v):
    return comb(u, v) if u >= 0 else (-1)**v * comb(v-1-u, v)


def expansion(a, x, v, s, q, b):
    # Multiplication by a^x on the binomial polynomial of index v.
    mod = q**b
    assert (a-1) % (q**s) == 0
    lhs = choose(x, v)*pow(a, x, mod) % mod
    rhs = sum(choose(x, v+i)*comb(v+i, v)*pow(a, v, mod)*pow(a-1, i, mod)
              for i in range((b+s-1)//s)) % mod
    assert lhs == rhs
    return rhs


def rows():
    rng = Random(50109)
    count = 0
    seen = set()
    for q, h, k in product(range(2, 36), range(1, 21), range(2, 13)):
        Y = 1+q*h
        value = Y**k
        m = 0
        terms = []
        while value:
            value, digit = divmod(value, q)
            if digit:
                terms.append((m, digit))
            m += 1
        assert terms[0] == (0, 1)
        n = len(terms)-1
        if n > 4:
            continue
        seen.add(n)
        b = terms[n][0]
        mod = q**b
        partials = [sum(d*q**m for m, d in terms[:i+1]) for i in range(n)]
        bases = [1]+[w*pow(v, -1, mod) % mod for v, w in zip(partials, partials[1:])]
        assert prod(bases) % mod == pow(Y, k, mod)
        suffixes = [Y] + [prod(bases[i:]) % mod for i in range(1, n)]
        for _ in range(4):
            a, j = rng.randrange(10), rng.randrange(1, 9)
            ell = [rng.randrange(10) for _ in range(n)]
            if n == 4:
                ell[0] -= 6
            z = pow(Y, a, mod)*prod(pow(g, l, mod) for g, l in zip(bases, ell)) % mod
            xs = [a+k*ell[0]] + [ell[i]-ell[i-1] for i in range(1, n)]
            vs = [rng.randrange(6) for _ in range(n)]
            lhs = pow(z, j, mod)*prod(choose(x, v) for x, v in zip(xs, vs))
            rhs = prod(expansion(pow(g, j, mod), x, v, max(1, term[0]), q, b)
                       for g, x, v, term in zip(suffixes, xs, vs, terms))
            assert (lhs-rhs) % mod == 0
            count += 1
    assert seen == {1, 2, 3, 4}
    return count


def costs():
    # Count the savings both by direct enumeration and by convolution.
    checks = 0
    for n in range(1, 5):
        for D in product(range(1, 4), repeat=n):
            for b in (3, 5, 9):
                s = [1, 2, 4, 7][:n]
                ranges = [range(d+(b-1)//a) for d, a in zip(D, s)]
                direct = sum(max(0, b-sum(a*max(0, t+1-d) for t, d, a in zip(r, D, s)))
                             for r in product(*ranges))
                counts = [1]+[0]*(b-1)
                for d, a in zip(D, s):
                    counts = [x*d+sum(counts[i-j] for j in range(a, i+1, a))
                              for i, x in enumerate(counts)]
                assert sum(x*(b-i) for i, x in enumerate(counts)) == direct
                integral = sum(Q(b**(1+sum(bits))*prod(D[i] for i in range(n) if not bits[i]),
                                 factorial(1+sum(bits))*prod(s[i] for i in range(n) if bits[i]))
                               for bits in product(range(2), repeat=n))
                assert direct <= integral
                checks += 1
    return checks


if __name__ == "__main__":
    constants()
    print(f"PASS {rows()} binomial row expansions on actual powers")
    print(f"PASS {costs()} direct, convolution and simplex comparisons")
