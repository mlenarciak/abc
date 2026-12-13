#!/usr/bin/env python3
"""Exact rank-one checks for the rational 23-dimensional example.

Requires only the Python 3 standard library. Entries are integers unless
the code explicitly introduces Fraction. No floating-point assertions.
"""
from fractions import Fraction
from hashlib import sha256
import json

def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]

def transpose(a):
    return [list(row) for row in zip(*a)]

def times(a, b):
    bt = transpose(b)
    return [[sum(x*y for x,y in zip(row,col)) for col in bt] for row in a]

def linear(a, x, b, y):
    return [[a*r+b*s for r,s in zip(u,v)] for u,v in zip(x,y)]

def sup(a):
    return max(abs(v) for row in a for v in row)

def exact(x):
    assert x.denominator == 1
    return x.numerator

def invert(a):
    """Gauss-Jordan with an independent multiplication check."""
    n = len(a)
    c = [list(map(Fraction,row+id_row)) for row,id_row in zip(a,eye(n))]
    det = Fraction(1)
    for j in range(n):
        r = next(i for i in range(j,n) if c[i][j])
        if r != j:
            c[r],c[j] = c[j],c[r]
            det = -det
        d = c[j][j]
        det *= d
        c[j] = [v/d for v in c[j]]
        for i in range(n):
            if i != j and c[i][j]:
                c[i] = [u-c[i][j]*v for u,v in zip(c[i],c[j])]
    b = [v[n:] for v in c]
    assert times(a,b) == eye(n)
    return det,b

def xgcd(a,b):
    if b == 0:
        return (a,1,0) if a>0 else (-a,-1,0)
    d,s,t = xgcd(b,a%b)
    return d,t,s-(a//b)*t

def construct_flag(d):
    """Eliminate rows, then shorten each basis column by earlier d's."""
    n = len(d)
    m = [row[:] for row in d]
    u = eye(n)  # stored by columns
    for j in range(n-1):
        for i in range(j+1,n):
            a,b = m[j][j],m[i][j]
            if not b:
                continue
            g,s,t = xgcd(a,b)
            r,l = a//g,b//g
            assert s*r+t*l == 1
            v,w = m[j],m[i]
            m[j] = [s*x+t*y for x,y in zip(v,w)]
            m[i] = [r*y-l*x for x,y in zip(v,w)]
            v,w = u[j],u[i]
            u[j] = [r*x+l*y for x,y in zip(v,w)]
            u[i] = [s*y-t*x for x,y in zip(v,w)]
        assert m[j][j] != 0
    assert times(transpose(u),m) == d
    dt = transpose(d)
    for j in range(n-1):
        coeff = [Fraction(0) for _ in range(j+1)]
        for i in range(j,-1,-1):
            rhs = int(i==j) - sum(m[i][h]*coeff[h] for h in range(i+1,j+1))
            coeff[i] = Fraction(rhs,m[i][i])
        for i in range(j):
            nearest = round(coeff[i])
            u[j] = [x-nearest*y for x,y in zip(u[j],dt[i])]
        assert 4*max(map(abs,u[j])) <= n*(n+1)
    u[-1] = eye(n)[0]
    return transpose(u)

def completion(d,u):
    n = len(d)
    # Columns 1, e_1, e_1+e_2, ..., e_1+...+e_{n-1}.
    v = [[int(j==0 or i<j) for j in range(n)] for i in range(n)]
    du,ui = invert(u)
    dv,vi = invert(v)
    assert abs(du)==abs(dv)==1
    w = times(times(ui,d),v)
    assert not any(w[i][j] for i in range(n) for j in range(i+1))
    c = [[exact(x) for x in row] for row in times(u,vi)]
    assert sup(c) <= n**2
    return c

def legendre(p):
    sq = {a*a % p for a in range(1,p)}
    return [[0 if i==j else 1 if (i-j)%p in sq else -1
             for j in range(p)] for i in range(p)]

def rank_one_check(d, c, z, adjust):
    """Y is a nonzero scalar times (X1)(1^t X)."""
    n = len(d)
    zd = linear(z,d,1,c)
    det,inv = invert(zd)
    assert abs(det)==1
    x = [[exact(v) for v in row] for row in inv]
    assert times(zd,x)==eye(n)
    rows = list(map(sum,x))
    cols = list(map(sum,transpose(x)))
    sigma = sum(rows)
    assert sigma and sigma==sum(cols)
    # E = X-Y0 is the inverse on 1^perp, extended by zero.
    # (I-EC)1 = n(X1)/sigma and 1^t(I-CE) = n(1^tX)/sigma.
    coeff = Fraction(1,sigma)+Fraction(n*n,sigma*sigma)*adjust
    assert coeff
    y = [[a*b*coeff for b in cols] for a in rows]
    error = sup(linear(1,x,-1,y))
    assert n**8*error <= 1
    print("det =",det,"  sup(C) =",sup(c),"  sup(X) =",sup(x))
    print("sha256(X) =",sha256(json.dumps(x,separators=(',',':')).encode()).hexdigest())
    print("floor(10^12 n^8 sup(X-Y)) =",10**12*n**8*error//1)
    return sup(x)

def check():
    n=23
    a = legendre(n)
    assert transpose(a)==linear(-1,a,0,a)
    i = eye(n)
    j = [[1]*n for _ in range(n)]
    assert times(a,transpose(a))==linear(n,i,-1,j)
    b = linear(1,a,-1,i)
    h = [[1]*(n+1)]+[[1]+row for row in b]
    assert times(h,transpose(h))==linear(n+1,eye(n+1),0,h)
    d = [[exact(Fraction(n*x+1,2)) for x in row] for row in transpose(b)]
    assert times(d,transpose(d))==linear(n*n*(n+1)//4,i,-n*(n+1)//4,j)
    u = construct_flag(d)
    c = completion(d,u)
    z = (2*n**7+n)//(n+1)+4*n*n
    print("Hadamard core, n =",n,"  z =",z)
    m = rank_one_check(d,c,z,Fraction(2,n*n*(n+1)*z))
    base = Fraction(n**(8*n-9),(n+1)**((n-1)//2))
    assert base*(1-Fraction(1,n**(15*n//2)))-Fraction(1,n**8) <= m
    assert m < Fraction(1001,1000)*base < n**164
    print("floor(10^12 M/M0) =",10**12*m//base)
    zeta = Fraction(40,41)
    assert 160/zeta==164
    assert Fraction(16,15)*(1+20/zeta)==Fraction(344,15)<n

    z = 283735458
    m = rank_one_check(d,c,z,Fraction(2,n*n*(n+1)*z))
    assert m < Fraction(100000032,100000000)*base
    print("floor(10^12 M/M0) =",10**12*m//base)
    print("PASS")

if __name__=="__main__":
    check()
