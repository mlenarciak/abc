"""Exact controls for fixed prime support on twists and the two-leg criterion."""
from math import gcd, isqrt

def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def add(a, k, b):
    return (a[0]+k*b[0], a[1]+k*b[1])


def reduced(v, w):
    while True:
        if dot(v, v) > dot(w, w):
            v, w = w, v
        n = dot(v, v)
        if abs(2*dot(v, w)) <= n:
            return v, w
        w = add(w, -((2*dot(v,w)+n)//(2*n)), v)


def lift_solns(nmax):
    # b == s_n a (mod d_n) is equivalent to the fourth-power condition.
    s, d = 0, 1
    for n in range(1, nmax+1):
        m = 5*d
        assert pow(13, 4, m)*pow(29, 4*s, m) % m == 1
        yield n, d, s
        vals = [s+d*j for j in range(5) if pow(13,4,5*m)*pow(29,4*(s+d*j),5*m) % (5*m) == 1]
        assert len(vals) == 1
        s, d = vals[0], m


def crt_b(s, d):
    b = s+d*((227-s)*pow(d,-1,256)%256)
    if b < d:
        b += 256*d
    assert b % 256 == 227 and b % d == s and d <= b < 257*d
    return b


def check_two(n, d, s):
    v, w = reduced((1,s), (0,d))
    l = dot(v, v)
    assert l <= 2*d and abs(v[0]*w[1]-v[1]*w[0]) == d
    if 4*l < d:
        return None
    assert 2*dot(w,w) <= 9*d
    # Round in the coset (1,227) + 256 Z² intersected with this lattice.
    # Start with (1,s), then choose the second congruence using (0,d).
    b0 = crt_b(s,d)
    scale = isqrt(d)
    det = v[0]*w[1]-v[1]*w[0]
    target = 2000*scale
    x, y = target-1, target-b0
    i = (2*(x*w[1]-w[0]*y) + 256*det)//(512*det)
    j = (2*(v[0]*y-x*v[1]) + 256*det)//(512*det)
    a, b = add(add((1,b0),256*i,v),256*j,w)
    assert a%256 == 1 and b%256 == 227 and (b-a*s)%d == 0
    assert 500*scale <= min(a,b) <= max(a,b) <= 3000*scale
    assert (pow(13,2*a,5*d)*pow(29,2*b,5*d)+1)%(5*d) == 0
    return (n,a,b)


def main():
    good = []
    for n, d, s in lift_solns(240):
        b = crt_b(s,d)
        assert (169*pow(29,2*b,5*d)+1)%(5*d) == 0
        z = check_two(n,d,s)
        if z:
            good.append(z)
    assert len(good) > 60
    print(f"CRT and reduction through 240 levels, {len(good)} balanced lattices.")
    print("Selected (depth, exponent of 13, exponent of 29):",good[:4])
    for n,a,b in good[:4]:
        u = 13**a*29**b
        f = u*u+1
        A = f*(f+1)
        h = 5**(n//2)
        assert f%(h*h) == 0 and h*h >= 5**(n-1)
        assert A*A-6*A*u*u+u**4 == (u**4-2)**2 and gcd(A,u) == 1
    # Exponent 3 is in a different residue class and supplies a small example.
    u = 13*29**3
    assert u*u+1 == 625*160840226


if __name__ == "__main__":
    main()
