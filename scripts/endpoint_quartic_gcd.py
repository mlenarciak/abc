"""Reproduce the finite 11-adic and dimension checks of Note 88."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, isqrt

# Coefficients in increasing order.
B = (1, 4, 4, 4, -2, 4, 4, 4, 1)


def irreducible_mod_five():
    for d in range(1, 5):
        for low in product(range(5), repeat=d):
            r = list(B)
            for i in range(len(B)-1, d-1, -1):
                for j, a in enumerate(low):
                    r[i-d+j] -= r[i]*a
            assert any(a % 5 for a in r[:d])


def value(x):
    return sum(c*x**i for i, c in enumerate(B))


def det(v, w):
    return v[0]*w[1] - v[1]*w[0]


def dot(v, w):
    return v[0]*w[0] + v[1]*w[1]


def add(v, a, w, b):
    return a*v[0]+b*w[0], a*v[1]+b*w[1]


def gauss(r, m):
    v, w = (m, 0), (r, 1)
    while True:
        if dot(v, v) > dot(w, w):
            v, w = w, v
        k = round(Fraction(dot(v,w), dot(v,v)))
        if k == 0:
            assert abs(det(v,w)) == m
            return v, w
        w = add(w, 1, v, -k)


def rows():
    assert value(2) == 1177
    assert sum(i*c*2**(i-1) for i,c in enumerate(B) if i) % 11 != 0
    r, m = 2, 11
    found = []
    example = None
    for _ in range(1, 33):
        s, = (r+j*m for j in range(11) if value(r+j*m) % (11*m) == 0)
        v, w = gauss(r,m)
        h = isqrt(256*m)
        # Cramer's rule bounds both basis coefficients for the whole box.
        I = h*(abs(w[0])+abs(w[1]))//m
        J = h*(abs(v[0])+abs(v[1]))//m
        group = []
        for i in range(-I, I+1):
            for j in range(-J, J+1):
                a, b = add(v,i,w,j)
                if not (2*b < a < 3*b and a <= h):
                    continue
                if gcd(a,b) != 1 or gcd(a*b,66) != 1:
                    continue
                assert (a-r*b) % m == 0
                if (a-s*b) % (11*m):
                    group.append((a,b))
        found.extend(group)
        for x,y in combinations(group,2):
            z, t = add(x,1,y,6), add(x,1,y,12)
            if gcd(66,z[0]*z[1]*t[0]*t[1]) != 1:
                continue
            if (z[0]-s*z[1]) % (11*m) and (t[0]-s*t[1]) % (11*m):
                four = [tuple(a//gcd(*p) for a in p) for p in (x,y,z,t)]
                assert len(set(four)) == 4
                x,y,z,t = four
                assert 2*det(x,z)*det(y,t) == det(x,t)*det(y,z)
                assert all((a-r*b) % m == 0 and (a-s*b) % (11*m)
                           and 2*b < a < 3*b and gcd(a*b,66)==1 for a,b in four)
                example = four
        r,m = s,11*m
    assert example is not None
    assert len(set(found)) == len(found) == 60
    return found, example


def quotient_rank(L,k):
    """Rank over F_101 of all bidegree-(L,L) multiples in (X^4+1,Y^4+1)^k."""
    pivots = {}
    for j in range(k+1):
        for x in range(L-4*j+1):
            for y in range(L-4*(k-j)+1):
                row = {(x+4*s,y+4*t): comb(j,s)*comb(k-j,t) % 101
                       for s in range(j+1) for t in range(k-j+1)}
                while row:
                    lead = max(row)
                    a = row[lead]
                    if lead not in pivots:
                        c = pow(a,-1,101)
                        pivots[lead] = {i: (c*v) % 101 for i,v in row.items()}
                        break
                    for i,v in pivots[lead].items():
                        new = (row.get(i,0)-a*v) % 101
                        if new:
                            row[i] = new
                        else:
                            row.pop(i,None)
    return len(pivots)


def main():
    irreducible_mod_five()
    data, four = rows()
    quartics = [a**4+b**4 for a,b in data]
    assert all(x % 11 for x in quartics)
    shared = [gcd(a,b) for a,b in combinations(quartics,2)]
    print("Endpoint rows, pairs, largest quartic gcd:", len(data),len(shared),max(shared))
    print("Four-row cross-ratio control:", four)
    tested = 0
    for L in range(4,25):
        for k in range(1,L//4+1):
            N = (L+1)**2
            assert quotient_rank(L,k) == N-8*k*(k+1)
            tested += 1
    print("Quartic ideal dimension checks:", tested)


if __name__ == "__main__":
    main()
