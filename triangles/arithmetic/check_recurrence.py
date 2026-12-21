"""Independent arithmetic checks of the square-class recurrence."""

from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def v3(n):
    assert n
    e = 0
    while n % 3 == 0:
        n //= 3
        e += 1
    return e


def mark(a, b, x, y):
    return a*x*x + b*y*y


def move(a,b,x,y,z):
    assert a > 0 and b >= 0 and a%3
    assert x>0 and y>0 and z>0 and y%3==0 and gcd(y,z)==1 and x*x == y*y+z*z
    f = mark(a,b,x,y)
    d = a*x**4 + b*y**4
    p = d*d + 4*b*y**4*f*z*z
    q = d*d - 4*a*x**4*f*z*z
    r = d*d - 4*x*x*y*y*f*f
    t = d*d + 4*a*b*x*x*y*y*z**4
    assert p%3 == r%3 == 1 and q%9 == 6
    u,v,w = abs(x*p), abs(y*q), abs(z*r)
    assert u*u == v*v+w*w and mark(a,b,u,v) == f*t*t
    g = gcd(v,w)
    assert g%3 and u%g==0
    u,v,w = u//g, v//g, w//g
    assert u>0 and v>0 and w>0 and gcd(v,w) == 1
    assert u*u == v*v+w*w and v3(v) == v3(y)+1
    m = mark(a,b,u,v)
    assert g*g*m == f*t*t
    assert isqrt(f*m)**2 == f*m
    return u,v,w


def main():
    cases = 0
    for m in range(2,60):
        for n in range(1,m):
            if (m-n)%2==0 or gcd(m,n)!=1:
                continue
            x,y,z = m*m+n*n, m*m-n*n, 2*m*n
            if y%3:
                y,z = z,y
            for a in (1,2,4,5,7,8,10,11):
                for b in range(12):
                    move(a,b,x,y,z)
                    cases += 1
    print(cases, "positive-triple tests, 96 coefficient pairs")
    for seed,values in [((5,3,4),(34,59,43)), ((13,12,5),(313,482,457))]:
        for (a,b),d in zip(((1,1),(2,1),(1,2)),values):
            x,y,z = seed
            assert mark(a,b,x,y)==d
            assert all(d%(p*p) != 0 for p in range(2,isqrt(d)+1))
            for n in range(1,5):
                x,y,z = move(a,b,x,y,z)
                assert y%2==seed[1]%2 and v3(y) == n+1
                t,rem = divmod(mark(a,b,x,y),d)
                assert not rem and isqrt(t)**2==t
                if n == 1:
                    print("Seed",seed,"coefficients",(a,b),"first image",(x,y,z),"kernel",d)
    print("PASS")


if __name__ == "__main__":
    main()
