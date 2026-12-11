"""Exact Gaussian shell, lift and neighboring-digit controls. Python 3.8+."""

from collections import defaultdict
from math import gcd, isqrt


def valuation(number, prime):
    assert number
    result = 0
    while number % prime == 0:
        number //= prime
        result += 1
    return result


def fourth_powers(u, modulus):
    ratio = (u + 1) * pow(u - 1, -1, modulus) % modulus
    return pow(u, 4, modulus), pow(ratio, 4, modulus)


def beta(u, modulus):
    k = (u*u + 1) // 2
    return ((k - 1) * pow(u, -1, modulus) + 2*k*k * pow(3*u, -1, modulus)) % modulus


def log_over_k(value, k):
    # value is a representative modulo k^4.
    assert (value - 1) % k == 0
    w, modulus = (value - 1) // k, k**3
    return (w - k*w*w * pow(2, -1, modulus) + k*k*w**3 * pow(3, -1, modulus)) % modulus


def check_log(u):
    k = (u*u + 1) // 2
    assert gcd(k, 6*u*(u-1)*(u+1)) == 1
    modulus, m = k**4, k**3
    x, y = fourth_powers(u, modulus)
    lx, ly = log_over_k(x, k), log_over_k(y, k)
    assert lx == (-4 - 4*k - 16*k*k * pow(3, -1, m)) % m
    assert ly == (4 * pow(u, -1, m) + 4*k*k * pow(3*u**3, -1, m)) % m
    b = beta(u, m)
    assert ly == b * lx % m
    assert (b*b + 1) % m == k*k * pow(3, -1, m) % m
    for r, t in ((1, 0), (0, 1), (-7, 3), (0, -6), (19, -10)):
        value = pow(x, r, modulus) * pow(y, t, modulus) % modulus
        assert log_over_k(value, k) == (r + b*t) * lx % m


def shell_check(u, limit):
    k = (u*u + 1) // 2
    modulus, k2 = k**3, k*k
    x, y = fourth_powers(u, modulus)
    radius = isqrt(limit)
    powers_x = {r: pow(x, r, modulus) for r in range(-radius, radius+1)}
    powers_y = {t: pow(y, t, modulus) for t in range(-radius, radius+1)}
    r2, observed = defaultdict(int), defaultdict(int)
    for r, xr in powers_x.items():
        for t, yt in powers_y.items():
            norm = r*r + t*t
            if not 1 <= norm <= limit:
                continue
            value = xr * yt % modulus
            assert (value - 1) % k == 0
            observed[norm] += gcd(k2, (value - 1) // k)
            r2[norm] += 1
    phi = list(range(limit + 1))
    for ell in range(2, limit + 1):
        if phi[ell] == ell:
            for idx in range(ell, limit + 1, ell):
                phi[idx] -= phi[idx] // ell
    predicted = defaultdict(int)
    for d in range(1, limit + 1):
        if k2 % d == 0:
            for norm in range(d, limit + 1, d):
                predicted[norm] += phi[d] * r2[norm // d]
    assert all(observed[n] == predicted[n] for n in range(1, limit + 1))


def specific_483(u):
    k = (u*u + 1) // 2
    prime = 6_358_997
    assert all(prime % d for d in range(2, isqrt(prime) + 1))
    assert valuation(k, 5) == 2 and valuation(k, prime) == 1
    for d, (r,t) in ((25, (4,3)), (prime, (-2506,281)),
                      (prime**2, (6_201_075,-1_408_372)), (25*prime, (10_867,6394))):
        assert r*r + t*t == d and (r + beta(u, d)*t) % d == 0
        m = k*d
        x, y = fourth_powers(u, m)
        assert pow(x, r, m) * pow(y, t, m) % m == 1
    m = 5**8
    x, y = fourth_powers(u, m)
    assert beta(u, 5**5) == 807
    for r,t,e in ((2318,1,7), (-1,2318,6)):
        value = pow(x, r, m) * pow(y, t, m) % m
        assert valuation(value - 1, 5) == e
    a = valuation(u - 1, 2)
    odd_minus = (u - 1) // 2**a
    assert a == 10 and a*a + (a-1)**2 == 181 and odd_minus % 25 == 19
    # Trial division by every odd integer also excludes every odd prime in range.
    assert all(odd_minus % d for d in range(3, 100_001, 2))


def neighbor_digits(u, p):
    k = (u*u + 1) // 2
    assert valuation(k, p) == 2
    s = k // (p*p) % p
    a = valuation(u - 1, 2)
    positive, negative = (u + 1) // 2, (u - 1) // 2**a
    assert gcd(positive, negative) == gcd(positive*negative, u*k) == 1
    p2 = p*p
    q2 = (pow(2, p - 1, p2) - 1) // p
    for side, coefficient in ((positive, -1), (negative, 1-2*a)):
        qside = (pow(side, p - 1, p2) - 1) // p
        assert (2*qside - coefficient*q2) % p == 0
    if q2:
        return None
    h = (pow(2, p - 1, p**3) - 1) // p2
    plus = (pow(positive, p - 1, p**3) - 1) // p2
    minus = (pow(negative, p - 1, p**3) - 1) // p2
    correction = s * pow(u, -1, p) % p
    assert (2*plus - s + h + correction) % p == 0
    assert (2*minus - s - (1-2*a)*h - correction) % p == 0
    assert plus or minus or (a*a + (a-1)**2) % p == 0
    return plus, minus


def wieferich_models():
    # These traces test the second-digit identities, with a moving integer trace.
    p, u0 = 1093, 371_057
    assert all(p % d for d in range(2, isqrt(p) + 1))
    assert pow(2, p-1, p*p) == 1 and valuation(u0 - 1, 2) == 4
    s0 = (u0*u0 + 1) // (2*p*p) % p
    assert neighbor_digits(u0, p) == (473, 554)
    h = (pow(2, p-1, p**3) - 1) // (p*p)
    inverse = pow(u0, -1, p)
    targets = (h * pow(1 - inverse, -1, p), 7*h * pow(1 + inverse, -1, p))
    for i, wanted in enumerate(targets):
        shift = (wanted - s0) * pow(32*u0, -1, p) % p
        u = u0 + 32*shift*p*p
        assert valuation(u-1, 2) == 4
        digits = neighbor_digits(u, p)
        assert digits[i] == 0 and digits[1-i] != 0


if __name__ == '__main__':
    for b in (0, 1, 2, 3, 4, 5, 11):
        u = 13*29**b
        check_log(u)
        shell_check(u, 1000)
    u = 13*29**483
    check_log(u)
    shell_check(u, 100)
    specific_483(u)
    assert neighbor_digits(u, 5) is None
    wieferich_models()
    print('7,100 signed shell identities passed on the original base and coefficient.')
    print('The 483 norm vectors, boundary at 5^5, odd-factor cutoff and all neighboring digits passed.')
