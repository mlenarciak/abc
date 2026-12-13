#!/usr/bin/env python3
"""Exact checks for rational-ratios.tex. Python 3 standard library.

The matrices at their final dimensions are intentionally never allocated.
We check the Hadamard, support, flattening, chain and shear identities,
including direct columns of the even constructions on small registers.
All normalized quantities are checked after clearing their square roots.
"""
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import isqrt


def bit(i):
    return i.bit_count() & 1


def signature(row):
    return sum((x < 0) << i for i, x in enumerate(row))


def transpose(a):
    return [list(row) for row in zip(*a)]


def check_signs(a):
    n = len(a)
    assert all(len(s) == n and set(s) <= {-1, 1} for s in a)
    v = [signature(s) for s in a]
    assert all(2*(x ^ y).bit_count() == n for i,x in enumerate(v) for y in v[:i])


@lru_cache(None)
def hadamard(n):
    p = n-1
    if n & (n-1) == 0:
        a = [[(-1)**bit(x & y) for y in range(n)] for x in range(n)]
    elif p % 4 == 3 and all(p % t for t in range(2, isqrt(p)+1)):
        sq = {x*x % p for x in range(1, p)}
        a = [[1]*n]+[[1]+[1 if (x-y) % p in sq else -1 for y in range(p)]
                      for x in range(p)]
    else:
        assert n>1 and n%2==0
        b = hadamard(n//2)
        a = [r+r for r in b] + [r+[-x for x in r] for r in b]
    check_signs(a)
    return a


def outer(q,m):
    """Use a binary linear permutation with invertible sum with identity."""
    assert m >= 4 and m & (m-1) == 0
    def alpha(i):
        # Polynomial basis modulo x^r+x+1. Both x and x+1 are units.
        return (i << 1) ^ ((m+3) if 2*i >= m else 0)
    def shift(i,j):
        if q%2:
            return i ^ ((j-1)&1)
        return i if j<q else alpha(i)
    sums=[]
    for i in range(m):
        s=0
        for j in range(1,q+1):
            s ^= shift(i,j)
            if q%2 and j%2==0:
                assert (shift(i,j)^shift(i,j-1)) & 1
        sums.append(s)
    assert sorted(sums)==list(range(m))
    for j in range(1,q+1):
        assert sorted(shift(i,j) for i in range(m))==list(range(m))
    # For a fixed outer shift, either all q inner arrows use first output
    # minus second input, or all use first input minus second output.
    assert all(sorted((j+x)%q for j in range(1,q+1))==list(range(q))
               for x in range(q))


def matrices(q,h):
    """Unnormalized G and sign of the hidden bent function."""
    a = hadamard(q*h)
    l = q*h*h
    w = h*h
    chirp = [(-1)**bit((x//h)&(x%h)) for x in range(w)]
    g = [[a[x//h][y//h]*(-1)**bit((x%h)&(y%h))*chirp[x%w]*chirp[y%w]
          for y in range(l)] for x in range(l)]
    check_signs(g)
    return g,chirp


def hidden(g,chirp,q,h):
    """Check GU, G^t U, and the final hidden Walsh operation."""
    w=h*h
    walsh=[signature([(-1)**bit(i&j) for j in range(w)]) for i in range(w)]
    @lru_cache(None)
    def flat(v):
        return all(abs(w-2*(v^r).bit_count())==h for r in walsh)
    gt=transpose(g)
    for a in range(q):
        s=slice(a*w,(a+1)*w)
        rows={signature(row[s]) for row in g}
        cols={signature(row[s]) for row in gt}
        assert all(flat(v) for v in rows|cols)
        if q%4==0:
            # For each hidden block verify every pair of row and column
            # sign functions with the extra sign from the third arrow.
            assert all(flat(r^c^signature(chirp)) for r in rows for c in cols)


def direct_even(q,h,g,chirp):
    """Apply the unnormalized actual arrows, retaining translations."""
    assert q%2==0
    w=h*h
    l=q*w
    def translate(z, a):
        return ((z//w+a)%q)*w+z%w
    def add(x,y):
        return ((x//w+y//w)%q)*w+((x%w)^(y%w))
    def walsh(v):
        base=(v//w)*w
        return [(base+j,(-1)**bit((v%w)&j)) for j in range(w)]
    fwd=g
    rev=transpose(g)
    def compressed(f):
        ans=[]
        for x in range(l):
            row=[]
            for i in range(l):
                c=sum(f[x][y]*s for y,s in walsh(i))
                assert abs(c)==h
                row.append(c//h)
            ans.append(row)
        return ans
    gu=compressed(fwd)
    gtu=compressed(rev)
    full=4 if q%4==0 else 6
    cols=list(product([0,l-1],[0,1,l-1]))
    for x0,y0 in cols:
        vec={(x0,y0):1}
        for j in range(1,q+1):
            out={}
            trans=(j==3 or (j==6 and full==6) or
                   (j>full and (j-full-1)%4>=2))
            f=fwd if j==1 else (gtu if trans else gu)
            for (x,y),z in vec.items():
                if not z:
                    continue
                x=translate(x,-(j-1))
                if j==3 and q%4==0:
                    z*=chirp[y%w]
                for r,sign in walsh(y):
                    first=translate(r,j)
                    for c,row in enumerate(f):
                        key=(first,add(c,y) if j==3 else c)
                        out[key]=out.get(key,0)+z*sign*row[x]
            vec=out
        target=(q*h**4)**(q//2)//l
        assert len(vec)==l*l and all(abs(v)==target for v in vec.values())
    return len(cols)


# Laurent polynomials in x = sqrt(L)*F, with x^t=L*x^(-1).
class Poly(dict):
    def __add__(a,b):
        c=Poly(a)
        for j,v in b.items():
            c[j]=c.get(j,0)+v
        return Poly((i,v) for i,v in c.items() if v)
    def __neg__(a):
        return Poly((j,-v) for j,v in a.items())
    def __mul__(a,b):
        c=Poly()
        for i,u in a.items():
            for j,v in b.items():
                c[i+j]=c.get(i+j,0)+u*v
        return Poly((i,v) for i,v in c.items() if v)
    def bound(a,l):
        return sum(abs(v)*Fraction(l)**(i//2)*((isqrt(l)+1) if i%2 else 1)
                   for i,v in a.items())


def mul(a,b):
    return [[a[i][0]*b[0][j]+a[i][1]*b[1][j] for j in range(2)] for i in range(2)]


def shears(l,t,s):
    """Verify the two by two factorization in the Laurent polynomial ring."""
    b=isqrt((4*s*s)//(t*t*l))
    b=(b+1)//2
    assert (t-1)**2*s*s<=b*b*t**4*l<=(t+1)**2*s*s
    assert b>0
    z,o,p,T=Poly(),Poly({0:1}),Poly({0:s}),Poly({0:t})
    a,c=Poly({1:b}),Poly({-1:l*b})
    r=[[o,T],[z,o]]
    v=[[o,z],[T,o]]
    f=mul(mul(r,[[p,z],[z,p+a]]),[[o,-T],[z,o]])
    g=mul(mul(v,[[p+(-c),z],[z,p]]),[[o,z],[-T,o]])
    assert f==[[p,T*a],[z,p+a]]
    assert g==[[p+(-c),z],[-T*c,p]]
    prod=mul(mul(f,g),f)
    # The proxy is S^3 * t*rho * R, with |t*rho-1| <= 1/t.
    proxy=[[z,p*p*T*a],[-p*p*T*c,z]]
    cost=sum((prod[i][j]+(-proxy[i][j])).bound(l)
             for i in range(2) for j in range(2))
    assert t*cost <= 80*s**3

def chain():
    """Explicit upper inversion and lower completion in small blocks."""
    i=[[1,0],[0,1]]
    def inverse(u):
        a,b=u[0]
        c,d=u[1]
        z=Fraction(1,a*d-b*c)
        return [[z*d,-z*b],[-z*c,z*a]]
    a=[i]+[[[j+1, 2],[1,1+j*j]] for j in range(1,10)]
    gamma=[[[1+j*j,j],[j,1]] for j in range(10)]
    c=list(map(inverse,gamma))
    p=[i]
    for j in range(1,10):
        p.append(mul(mul(p[-1],a[j]),gamma[j]))
    for x in range(10):
        for y in range(10):
            ans=mul(mul(gamma[x],inverse(p[x])),p[y])
            mat=gamma[x]
            if x<=y:
                for j in range(x+1,y+1):
                    mat=mul(mul(mat,a[j]),gamma[j])
            else:
                mat=inverse(a[x])
                for j in range(x-1,y,-1):
                    mat=mul(mul(mat,c[j]),inverse(a[j]))
            assert ans==mat


def moving_shears():
    # A two by two chain with noncommuting arrows and moving permutations.
    # This isolates the conjugation and does not model the support counts.
    ident=[[1,0],[0,1]]
    swap=[[0,1],[1,0]]
    orth=[Fraction(3,5),Fraction(4,5)]
    x,y=orth
    a=[[x,-y],[y,x]]
    t=17
    rho=Fraction(1,t)
    s=[ident,[[1,t],[0,1]],[[1,0],[t,1]],[[1,t],[0,1]],ident]
    sinv=[ident,[[1,-t],[0,1]],[[1,0],[-t,1]],[[1,-t],[0,1]],ident]
    p=[ident,swap,swap,ident]
    pert=[ident,[[1,0],[0,1+rho]],[[1-rho,0],[0,1]],[[1,0],[0,1+rho]]]
    prod=ident
    g=ident
    for i in range(4):
        gamma=mul(mul(p[i],sinv[i]),mul(s[i+1],p[i]))
        prod=mul(prod,gamma)
        if i==3:
            break
        first=mul(mul(mul(p[i],pert[i+1]),p[i]),a)
        second=mul(transpose(a),mul(p[i],p[i+1]))
        prod=mul(mul(prod,first),second)
        g=mul(g,mul(mul(s[i+1],pert[i+1]),sinv[i+1]))
    assert prod==mul(g,p[3])


def scales(q,h,m):
    l=q*h*h
    d=(m*l)**2
    k=q+1
    M=m*k
    t=M*(m*l)**5
    s=k**6*q*d**5*(d*d+1024*M**4)
    zsq=M*M*q*h**4*s*s
    assert t % M == 0 and s==k**6*q*d**7*(1+Fraction(1024*M**4,d*d))
    assert t>=4 and t**4*l<=4*s*s and 64*t**4<=zsq
    assert zsq>=d**15
    assert M*M*q*h**4*zsq*d**4==(k*d)**16*(d*d+1024*M**4)**2
    assert M*M*l*(Fraction(81,t)+Fraction(432*t*t,(m*l)**15))<=Fraction(1024*M**4,d*d)
    if q%2:
        shears(l,t,s)


def main():
    chain()
    moving_shears()
    cases=((6,2,32),(8,2,8),(22,2,16),(24,2,8),(32,2,4),
           (11,4,4),(27,4,8))
    for q,h,m in cases:
        hadamard((q+1)*m)
        outer(q,m)
        g,chirp=matrices(q,h)
        hidden(g,chirp,q,h)
        count=direct_even(q,h,g,chirp) if q<=8 else 0
        for step in (0,1,7,30):
            scales(q,h<<step,m)
        print(f"q={q:2d}, h={h}, m={m:2d}, L={len(g):3d}, direct columns={count}  PASS")
    # k=24 would have L=5888 at h=16. Check its two small Hadamard
    # seeds plus the support permutation and the shear estimates.
    hadamard(23*16)
    hadamard(24*4)
    outer(23,4)
    scales(23,16,4)
    print("q=23, h=16, seed Hadamards, shifts, Laurent shear and scale checks PASS")
    for q in range(22,201):
        outer(q,8)
        scales(q,16,8)
    print("q from 22 through 200, shifts and scale bounds only PASS")
    print("PASS")


if __name__=="__main__":
    main()
