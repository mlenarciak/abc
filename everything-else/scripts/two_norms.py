"""Exact integer checks for the two norms, one denominator and benchmark slice."""
from math import gcd, isqrt

def radical(n):
    assert n > 0
    d, r = 2, 1
    while d*d <= n:
        if n % d == 0:
            r *= d
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d+2
    return r*n


def split(n):
    """Return h and squarefree m in n=m h², by trial division on small inputs."""
    assert n > 0
    d, h = 2, 1
    while d*d <= n:
        while n % (d*d) == 0:
            h *= d
            n //= d*d
        d += 1
    return h, n


def check_chart(a, t, g, d, k, *, factor=True):
    assert 0 < t*t < a and gcd(t, a) == 1 and (t+a) % 2 == 1
    assert g == a*a - 6*a*t*t + t**4 > 0
    assert d*k*k == a*g
    l, r, h = (a+t*t)**2*g, 16*a*a*t**4, (a-t*t)**4
    assert gcd(l, r) == 1 and l+r == h and a**4 <= 16*h
    if factor:
        j = radical(t)
        s = radical(2*t*a)  # computed below without factoring the large product
        for n in (g, a+t*t, a-t*t):
            w = radical(n)
            s = (s // gcd(s, w))*w
        assert s*s <= 4*j*j*d*a**7


def check_pair(u, v):
    assert gcd(u,v) == 1
    f, w = u*u+v*v, u*u+2*v*v
    a = f*w
    assert gcd(f,w) == 1
    assert v**4+u*u*w == f*f and gcd(v,u*u*w) == 1
    z, d = split(a)
    assert z*z*d == a and z*radical(a) <= a
    assert z == split(f)[0]*split(w)[0]
    if u % 2:
        s = abs(u**4-2*v**4)
        check_chart(a, u*v, s*s, d, z*s, factor=False)
    return z


def check_legs(a, b):
    if b % 2 == 0:
        a, b = b, a
    c = a+b
    x, y, z = b*(c+a), 2*c*a, c*c+a*a
    assert x % 2 and y % 2 == 0 and gcd(x, y) == 1
    assert x*x+y*y == z*z and c*c <= z <= c**3
    assert radical(x*y) <= 4*c*radical(a*b*c)
    d, s = x*x+2*y*y, abs(x**4-2*y**4)
    check_chart(d*z*z, x*y, s*s, d, z*s, factor=False)


def main():
    n_pairs = n_charts = n_legs = 0
    for u in range(1, 81):
        for v in range(1, 81):
            if gcd(u, v) != 1:
                continue
            check_pair(u, v)
            n_pairs += 1
            if u+v <= 80:
                check_legs(u, v)
                n_legs += 1
    for a in range(1, 550):
        for t in range(1, isqrt(a)+1):
            g = a*a - 6*a*t*t + t**4
            if g <= 0 or gcd(a, t) != 1 or (a+t) % 2 == 0:
                continue
            k, d = split(a*g)
            check_chart(a,t,g,d,k)
            n_charts += 1

    # Exercise the repeated-factor formulas before the progression.
    controls = []
    for b in range(0, 4):
        x = 29**b
        v = (13*x)**2 + 1
        h, m = split(v)
        assert h*h*m == v
        if h > 1:
            controls.append((b,h))
    benchmark = [227,483,739,995]
    for b in list(range(5))+benchmark:
        x = 29**b
        t = 13*x
        f = t*t+1
        s = abs(t**4-2)
        assert f*(f+1) <= 2*f*f
        assert x**8 <= (f*(f+1))**2 <= 4*170**4*x**8
        for h in (1, 5, 17, 25, 41, 101, 193):
            if f % (h*h) == 0:
                d = (f//(h*h))*(f+1)
                check_chart(f*(f+1),t,s*s,d,h*s,factor=False)
    print(f"Norm pairs {n_pairs}, primitive sums {n_legs}, outer charts {n_charts}.")
    print(f"Small repeated factors {controls}, progression exponents {benchmark}.")


if __name__ == "__main__":
    main()
