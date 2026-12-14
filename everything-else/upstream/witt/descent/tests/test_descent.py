#!/usr/bin/env python3
"""Independent finite-field stress tests for amplitude descent.
All test polynomials are ordinary sparse polynomials over prime fields.
No library for formal derivatives or polynomial algebra is required.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
from math import comb
from random import Random

random = Random(20261214)
counts = Counter()

# Represent a monomial as (B-degree, tuple of Y-exponents).
def add(P, key, value, p):
    value = (P.get(key, 0) + value) % p
    if value:
        P[key] = value
    else:
        P.pop(key, None)

def constant(r):
    return {(0, (0,)*r): 1}

def mul(P, R, p):
    out = {}
    for (b, a), c in P.items():
        for (u, t), d in R.items():
            add(out, (b+u, tuple(j+k for j, k in zip(a, t))), c*d, p)
    return out

def invariants(P):
    assert P
    energies = {b+sum(j*e for j,e in enumerate(a, 1)) for b,a in P}
    assert len(energies) == 1
    M = max(sum(a) for b,a in P)
    assert all(b>=2*(M-sum(a)) for b,a in P)
    return energies.pop(), M

def expand(P, p):
    """Expand P(B, X + lambda v(z)). Keys (lambda, B, z, X)."""
    out = {}
    for (B,a), c in P.items():
        terms = [(0, 0, (), c)]
        for j,k in enumerate(a, 1):
            terms = [(u+s, z+j*s, x+(k-s,), t*comb(k,s)%p)
                     for u,z,x,t in terms for s in range(k+1)
                     if (t*comb(k,s))%p]
        for u,z,x,t in terms:
            add(out, (u,B,z,x), t, p)
    return out

def charges(ex, p):
    ts = []
    for c in range(p):
        translated = {}
        for (u,B,z,x),t in ex.items():
            add(translated, (B+z,x), t*pow(c,u,p), p)
        M=max(sum(x) for B,x in translated)
        ts.append(max(B+2*(M-sum(x)) for B,x in translated))
    return ts

def test(P, r, p, source):
    L, M = invariants(P)
    counts["polynomials"] += 1
    counts[source] += 1
    counts["r >= p"] += r>=p
    counts["degree >= p"] += M>=p
    assert p>=5 and r>=2
    D = None
    S = 0
    steps = []
    for i in range(r//2):
        E,degree = invariants(P)
        assert all(not any(a[:2*i+1]) for B, a in P)
        ex = expand(P,p)
        ts = charges(ex,p)
        if D is None:
            D = [max(ts[0],x) for x in ts]
            ordered = [D[0]] + sorted(D[1:])
        assert all(x<=d-S for x,d in zip(ts,D))
        u = max(t[0] for t in ex)
        H = {(B,z,x):c for (l,B,z,x),c in ex.items() if l==u}
        b = min(z for B,z,x in H)
        diag = {}
        for (B,z,x),c in H.items():
            for j in range(z+1):
                add(diag,(j,B+z-j,x),comb(z,j)*c,p)
        n = min(j for j,B,x in diag)
        mlow = min(sum(x) for j,B,x in diag if j==n)
        # Least z coefficient of H=(z-B)^n Q gives (-B)^n [z^b]Q.
        P = {(B-n,x):c*(-1)**n%p for (B,z,x),c in H.items() if z==b}
        assert all(B>=0 and not any(x[:2*i+3]) for B,x in P)
        E1,degree1 = invariants(P)
        assert E1==E-b-n and degree1<=degree-u
        assert b+n+2*degree1<=r*u
        for j in range(4,p+1):
            assert j*(b+n+2*(degree-u)) <= sum(ordered[:j])-j*S+(r+2-2*j)*u+(r+2)*(j-1)*n
            counts["noncap checks"] += 1
        counts["positive diagonal order"] += n>0
        counts["positive transverse degree"] += degree1>0
        counts["different transverse degrees"] += degree1!=mlow
        counts["extracted steps"] += 1
        steps.append((b,n,u))
        S += n
    terminal,md = invariants(P)
    assert md==0 and terminal<=D[0]-S
    assert sum(b+n for b,n,u in steps)+terminal==L
    assert sum(u for b,n,u in steps)<=M
    for h in {max(Q(0),Q(r+2,p)-2),Q(r,4),Q(r,p)+1,Q(r,2)}:
        if h>=r:continue
        zs=[];ws=[]
        for i in range(len(steps)):
            cap=min(Q(1),(2*i+2+h)/(r+2))
            wt=min(Q(1),4*(1-cap)/3)
            ws.append(wt)
            if cap>=Q(1,4):
                z=wt*sum(ordered[:4])/4
            else:
                rem=Q(1);z=Q(0)
                for d in ordered:
                    prob=min(rem,cap)
                    rem-=prob
                    z+=prob*d
                assert not rem
            zs.append(z)
        assert L<=h*M+sum(zs)+D[0]*max(Q(1),r-h-sum(ws[1:]))
        counts["finite proposition checks"] += 1

def hankel(r,p,n,shift,center):
    """det(Y_(shift+i+j) - center B^(shift+i+j))."""
    assert shift>=2 and shift+2*n-2<=r
    H = {}
    for seq in permutations(range(n)):
        sign=(-1)**sum(x>y for i,x in enumerate(seq) for y in seq[i+1:])
        product = constant(r)
        for i,j in enumerate(seq):
            k=shift+i+j
            a = tuple(int(l==k) for l in range(1,r+1))
            R = {(0,a):1,(k,(0,)*r):-center}
            product = mul(product,R,p)
        for key,c in product.items():
            add(H,key,c*sign,p)
    return H

def invariant(r,k,p):
    """Y_k - B Y_(k-1), invariant under every tested shift."""
    assert k>=2
    P={}
    for i,c in enumerate([1,-1]):
        P[(i,tuple(int(j==k-i) for j in range(1,r+1)))]=c%p
    return P

def sample(r,p):
    while True:
        M=random.randrange(1,6)
        L=random.randrange(2*M,1+r*M)
        P={}
        for _ in range(12):
            m=random.randrange(M+1)
            a=[0]*r
            for _ in range(m):
                a[random.randrange(1,r)]+=1
            B=L-sum(j*k for j,k in enumerate(a,1))
            if B>=2*(M-m):
                add(P,(B,tuple(a)),random.randrange(1,p),p)
        if P:return P

def main():
    for p in (5,7,11):
        for r in (5,6,7,8,9,12):
            for _ in range(9):
                test(sample(r,p),r,p,"random")
            for c in (0,1,2):
                for n in range(2,min(r//2,4)+1):
                    R=hankel(r,p,n,2,c)
                    test(R,r,p,"Hankel")
                    test(mul(R,invariant(r,r,p),p),r,p,"Hankel times invariant")
            # The linear summand realizes n=0 while a quadratic minor
            # realizes b=2 in H. The two transverse degrees differ.
            P=mul(invariant(r,3,p),invariant(r,5,p),p)
            for key,coeff in mul(invariant(r,4,p),invariant(r,4,p),p).items():
                add(P,key,-coeff,p)
            P[(3,tuple(int(j==5) for j in range(1,r+1)))]=1
            test(P,r,p,"mixed transverse witness")
            U=invariant(r,r,p)
            for k in (1,2,p,p+1):
                R=constant(r)
                for _ in range(k):
                    R=mul(R,U,p)
                test(R,r,p,"invariant powers")
    assert counts["different transverse degrees"]>0
    for key in sorted(counts):
        print(f"{key:32} {counts[key]}")
    print("PASS")

if __name__=="__main__":
    main()
