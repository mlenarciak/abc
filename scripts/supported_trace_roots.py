"""Exact interval tests for all three root approximations of signed Pell words.

Every comparison with a real dth root is made by raising rational endpoints
to the dth power. No floating point logarithms or radicals are used.
"""
from fractions import Fraction as Q
from itertools import product


def binom(x, j):
    out = Q(1)
    for i in range(j):
        out *= (x-i)/(i+1)
    return out


def trace(k, a, v):
    f = 1+a*v
    x, y, z, w = 1, 0, 0, 1
    for j in range(k):
        for power in (j, k-1-j):
            b = a*f**power
            x, y, z, w = b*x+y, x, b*z+w, z
    assert y == z and x*w-y*y == 1
    s = a*f**k+v
    t = s*x+2*y
    assert w+s*y == x*f**k
    assert t*t+4 == x*x*(s*s+4*f**k)
    return t


def check_interval(target, d, left, right):
    assert left < right
    if d % 2:
        assert left**d < target < right**d
    else:
        assert left*right > 0
        lo, hi = sorted((left**d, right**d))
        assert lo < target < hi


def coefficients(k, d, y, m):
    # Solve the quadratic for t, multiply t(t+y*Delta)^k, then use
    # d*R*J' = R'*J where J^d = R and J(0) = R(0) = 1.
    t = [Q(1), Q(1)]
    for j in range(2, m+1):
        t.append((1-y)*t[-1]-sum(t[i]*t[j-i] for i in range(1, j)))
    w = t[:]
    w[1] += y
    r = t[:]
    for _ in range(k):
        r = [sum(w[i]*r[j-i] for i in range(j+1)) for j in range(m+1)]
    c = [Q(1)]
    for j in range(1, m+1):
        c.append(sum(((d+1)*i-d*j)*r[i]*c[j-i] for i in range(1, j+1))/(j*d))
    return c


def check_first_two(k, d, h, negative, first):
    if first:
        a = 5*h**d
        f = 1+a*(-1001 if negative else 1001)
        m = k//d
        scale = h*a**(2*m)*f**(k*m)
        divisor = 5
    else:
        # Force f ≡ 1 mod a on both signs.
        a = 2
        f = (-3 if negative else 3)*h**d
        n, r = divmod(k*k, d)
        m = ((2*k+1)//d-1)//2
        assert (2*k+1) == d*(2*m+1) and 0 < r < d and n >= k*m
        scale = h**r*a**(2*m+1)*f**n
        divisor = 3**r
    v = (f-1)//a
    assert 1+a*v == f
    delta = Q(1, a*a*f**(k-1))
    c = coefficients(k, d, Q(1, f), m+1)
    b = binom(Q(k+1, d), m+1)
    assert coefficients(k, d, Q(0), m+1)[-1] == b != 0
    approx = scale*sum(c[i]*delta**i for i in range(m+1))
    error = scale*b*delta**(m+1)
    target = Q(abs(trace(k, a, v)), divisor)
    if d % 2 and scale < 0:
        target = -target
    lo, hi = sorted((approx+error/2, approx+2*error))
    check_interval(target, d, lo, hi)
    if k == d == 2:
        # Include the constant correction for A of subpower size.
        assert (approx+error)**2 != target


def check_last(k, a, h, d, resonance=False):
    n = k+1
    g = Q(1, n)
    nu = k-1+g
    x, b, e = (binom(nu, j) for j in (k, k+1, k+2))
    c = -(1-g)*(1-g/2)
    assert 0 < x < 1 and b < 0 and 0 < e < 1
    assert c-e/b == -(2-g)*(k*k-2)/(2*(k+1)*(k+2)) < 0
    v = d*h**n
    s = a*v
    H = h*a*a*sum(binom(nu, j)*s**(k-1-j) for j in range(k))+h
    W = h**k*H+x*a/d
    target = Q(trace(k, a, v), d)*h**(k*n)
    approx = Q(1, d*a)+b/(d*d*h**n)+c/(d*d*a*a*h**n)+e/(d**3*a*h**(2*n))
    width = 8*(Q(1, a**3*h**n)+Q(1, a**2*h**(3*n)))
    lo, hi = approx-width, approx+width
    check_interval(target, n, W+lo, W+hi)
    if resonance:
        assert d*h**n+b*a == 0
        assert hi < 0
    if a == h**k:
        # The correction is t*(x*A/d+t)-x/d².  Use interval arithmetic.
        assert lo*hi > 0
        lead = x*b*a/(d**3*h**n)
        for t, u in product((lo, hi), repeat=2):
            assert abs((x*a/d+t)*u-x/(d*d)-lead) < abs(lead)/4
        w = 2*k*k+k
        weights = (w, 3*w+2*k, 2*w, w-2*k, 2*w+2*k, w-1, -2*k)
        assert len(set(weights)) == 7 and sum(weights) == 10*w-1


def main():
    first = second = third = resonances = 0
    for k in range(2, 13):
        for d in range(2, 2*k+2):
            for negative in (True, False):
                if k % d == 0:
                    check_first_two(k, d, 101, negative, True)
                    first += 1
                if (2*k+1) % d == 0:
                    check_first_two(k, d, 101, negative, False)
                    second += 1
        for d, h in product((-3, -1, 1, 2), (19, 53)):
            for a in (2, h**k, h**(k+1)):
                check_last(k, a, h, d)
                third += 1
        if k <= 6:
            b = binom(k-1+Q(1, k+1), k+1)
            h = max(30, 30*abs(b.numerator))
            a = -h**(k+1)/b
            assert a.denominator == 1
            check_last(k, int(a), h, 1, True)
            resonances += 1
    print(f"Signed rational root intervals at 2 <= k <= 12: A={first}, F={second}, V={third}.")
    print(f"Balanced residuals={third//3}, exact first-order cancellations={resonances}.")


if __name__ == "__main__":
    main()
