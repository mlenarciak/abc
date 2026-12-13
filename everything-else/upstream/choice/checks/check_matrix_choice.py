"""Exact checks for the two exceptional matrix orders and their break points.

Python 3 standard library. The logarithm enclosure uses a positive-term
series with its geometric tail. No floating point comparison enters.
"""
from fractions import Fraction as Q
from math import gcd, prod
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def logs(x):
    assert x > 1
    y = (x - 1) / (x + 1)
    n = 48
    lo = 2 * sum(y**i / i for i in range(1, 2*n, 2))
    hi = lo + 2 * y**(2*n+1) / ((2*n+1) * (1-y*y))
    return lo, hi


def exception(d, left, right):
    x = Q(d, d+1)
    c2 = ((1+x)**2 / d)**d * (1-x*x)
    assert c2 > 1
    assert (1-x*x)**(2*d) * 16 > c2
    assert (1+x)**2 > d
    assert c2 == {1: Q(27,16), 2: Q(3125,2916)}[d]
    a, b = logs(c2)
    u, v = logs(Q(2))
    assert 0 < 1 - b/(4*u) < 1 - a/(4*v)
    low = 20*d/(1-a/(4*v))
    high = 20*d/(1-b/(4*u))
    assert Q(left) < low < high < Q(right)
    print("order", d+1, "threshold in", (left, right))


def rational(P, D, top, z, s):
    d = len(top)
    sigma = Q(s)
    assert sigma > 20*d
    assert all(gcd(x, y) == 1 for x, y in combinations([P,D,*top,z], 2))
    t = max(P, D)
    scale = Q(d+1, 2*d+1)
    archY2 = sum((Q(x,P*D)*scale)**2 for x in top)
    archE2 = sum((Q(x,P*D)*(1-scale))**2 for x in top) + Q(z,P)**2
    assert 0 < archE2 <= 1 and 0 < archY2 <= 1
    total2 = archE2 * Q(P, prod(top) * z)**2
    # h = log(t) / 10. Compare total2 against t^(-sigma/5).
    k = sigma / 5
    assert total2**k.denominator * t**k.numerator < 1
    assert t**k.numerator > 16**k.denominator
    print("rational order", d+1, "sigma", s, "squared norms", archE2, archY2)


exception(1, "24.65245813", "24.65245814")
exception(2, "41.02422590", "41.02422591")
rational(13, 12, [233], 11, "20.67")
rational(98, 97, [11201, 11199], 73, "40.02")
print("PASS")
