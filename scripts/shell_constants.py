#!/usr/bin/env python3
"""Independent rational checks of the parameters and local bounds of Paper 23."""
from fractions import Fraction as F
from math import comb, factorial
from random import Random


def exp_lower(x):
    return sum(x**j / factorial(j) for j in range(19))


def rates():
    eps = F(1, 300)
    # First three columns are lower/upper endpoints and the sample in (2).
    for left, right, x, upper in [
        (F('0.05'), F('0.25'), F(1), F('0.8')),
        (F('0.25'), F('0.4'), F(1), F('0.981')),
        (F('0.4'), F('0.44'), F('0.4'), F('0.99')),
    ]:
        assert x / ((exp_lower(x)-1)*(1-x*right)) < upper
        assert left*(1-upper) > eps
    assert 12 / ((exp_lower(F(12))-1)*(1-12*F('0.05'))) < F('0.001')
    assert 1-eps/F('0.44') == F(131, 132)
    cost = F('0.00765')
    assert F(132, 131)-1+eps/999 < cost
    # The next strict rational inequalities suffice by 1 - 1/x <= log x <= x - 1.
    b, f, tau, w = map(F, ['0.99', '0.0025', '1.01008', '0.00758'])
    assert (1-f)/b-1 < w < F('0.76')*(1-1/tau)
    assert 56*(1/b-1+w) < 1 and 96*(1/b-1) < 1
    assert 56*w < F(1, 2) and tau*b < 1
    assert 7 < F('0.0075')*exp_lower(F('6.9925'))
    assert 30 < F('0.024')*exp_lower(F('7.19424'))
    for rho, g, fraction, kappa, omega, delta in [
        (96, F('0.07'), F(0), F(0), 7, F('0.008')),
        (56, F('0.99'), f, F('0.14'), 30, F('0.025')),
    ]:
        left = rho*((1-b)*g-fraction*(2*g+kappa))
        right = delta*(1+eps)+omega*cost
        assert left-right > F('0.0025')
        print(f"rho={rho} left={left} right<={right} margin>={left-right}")


def local_terms():
    """Check the unreduced Taylor identity including a non-unit c and e < q h."""
    rng = Random(231)
    total = nonunit = deficit = 0
    for _ in range(600):
        p = rng.choice([2, 3, 5, 7])
        h, e = rng.randrange(1, 4), rng.randrange(1, 9)
        q = rng.choice([2, 3, 5])
        c = rng.randrange(1, 16)
        z, w = 1+p**e, c+p**h*rng.randrange(-4, 5)
        K, D = 15, rng.randrange(2, 15)
        n, y = rng.randrange(25), rng.randrange(K+1)
        beta = rng.randrange(min(D, y+1))
        nonunit += c % p == 0
        deficit += e < q*h
        value = comb(y, beta)*z**n*c**(K-y)*w**(y-beta)
        full = tail = 0
        for a in range(n+1):
            for j in range(y-beta+1):
                term = (comb(n, a)*comb(y, beta+j)*comb(beta+j, beta) *
                        c**(K-beta-j)*(z-1)**a*(w-c)**j)
                full += term
                if q*a+beta+j >= D:
                    tail += term
        assert full == value
        need = F(D-beta)*min(F(h), F(e, q))
        power = -(-need.numerator//need.denominator)
        assert tail % p**power == 0
        total += 1
    assert min(nonunit, deficit) > 40
    print(f"PASS {total} Taylor expansions, {nonunit} nonunits, {deficit} with e < q h")


if __name__ == "__main__":
    rates()
    local_terms()
