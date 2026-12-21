"""Exact checks for the all-n Eisenstein transfer and its constants."""

from math import gcd


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def Q(x, y):
    return x*x + x*y + y*y


def G(x, y):
    return x*y*(x+y)


def J(x, y):
    return (x-y)*(2*x+y)*(x+2*y)


def test(a, b, cutoff):
    assert 0 < a <= b and gcd(a, b) == 1
    c = a+b
    u, v = a*a, b*(a+c)
    k = Q(u, v)
    g = G(u, v)
    j = J(u, v)
    assert u+v == c*c and gcd(u, v) == 1 and g%3 == 0
    assert g == a*b*c*(a+c)*a*c and gcd(k, 3*g) == 1
    assert 4*k >= 3*c**4 and 4*k >= c*c*(a+c)**2
    assert j*j + 27*g*g == 4*k**3 and gcd(k,j) == 1
    t, s, last, mult = 1, 0, 0, 1
    for n in range(1, cutoff+1):
        t, s = u*t-v*s, v*t+(u+v)*s
        z = G(t,s)
        assert Q(t,s) == k**n
        assert z == g*mult and z and gcd(z,k) == gcd(t,s) == 1
        assert mult**2 <= n*n*k**(3*(n-1))
        assert (mult - pow(j,n-1,k)) % k == 0
        U, V, W = sorted([abs(t), abs(s), abs(t+s)])
        assert U+V == W and Q(U,V) == k**n
        assert abs(z) == G(U,V) and gcd(U,V) == 1
        assert W <= 2*c**(2*n)
        assert (c*k*(a+c)*abs(mult)) <= 2*n*W**3
        h = J(V,U)//2
        x, y = 27*(G(U,V)//2)**2, h*h
        assert x+y == k**(3*n) and gcd(x,y) == 1 and x*y > 0
        assert 3*h*W**3 <= 4*k**(3*n)
        last,mult = mult,j*mult-k**3*last


def balanced(a, b, cutoff):
    """Use the larger summand for the square in the second construction."""
    c = a+b
    u,v = b*b,a*(b+c)
    k = Q(u,v)
    g = G(u,v)
    assert c*c<=k<=c**4 and gcd(u,v)==1 and gcd(k,3*g)==1
    assert g == a*b*b*c*c*(b+c) and 4*g>=a*k*(b+c)
    x,y = 1,0
    for n in range(1,cutoff+1):
        x,y = u*x-v*y,v*x+(u+v)*y
        U,V,W = sorted((abs(x),abs(y),abs(x+y)))
        assert U>0 and U+V==W and gcd(U,V)==1 and Q(U,V)==k**n
        t,rem = divmod(G(U,V),g)
        assert not rem and 4*g*t <= W**3
        assert a*k*(b+c)*t<=W**3


if __name__ == "__main__":
    limit, nmax = 300, 20
    count = 0
    for c in range(2,limit+1):
        for a in range(1, c//2+1):
            if gcd(a, c) == 1:
                test(a, c-a, nmax)
                balanced(a, c-a, nmax)
                count += 1
    print(count, "primitive inputs, both constructions, exponents 1 to", nmax)
    print("PASS")
