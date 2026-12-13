#!/usr/bin/env python3
"""Check residual commutators and the Legendre direction over small finite fields."""
from math import comb
from random import Random
from itertools import product


def rank(rows, p):
    b = {}
    for row in rows:
        a = {i:x%p for i,x in enumerate(row) if x%p}
        while a:
            i = min(a)
            if i not in b:
                inv = pow(a[i], -1, p)
                b[i] = {j:(v*inv)%p for j,v in a.items()}
                break
            c = a[i]
            for j,v in b[i].items():
                a[j]=(a.get(j,0)-c*v)%p
                if not a[j]:
                    del a[j]
    return len(b)


def primes(a,b):
    return [p for p in range(a,b+1) if all(p%i for i in range(2,int(p**0.5)+1))]

def conv(X,Y,p):
    Z=[0]*(len(X)+len(Y)-1)
    for i,x in enumerate(X):
        for j,y in enumerate(Y):
            Z[i+j]=(Z[i+j]+x*y)%p
    return Z

def carry(p,a):
    return [0]+[pow(a,1-j,p)*pow(j,-1,p)%p for j in range(1,p)]

def Q(p,a):
    return [comb((p-1)//2,i)**2*pow(a,-i,p)%p for i in range((p+1)//2)]

def val(F,a,p):
    return sum(c*pow(a,i,p) for i,c in enumerate(F))%p

def residual(f,z,p):
    return [[f[(i-j)%p]*(z if i<j else 1)%p for j in range(p)] for i in range(p)]

def mm(A,B,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)] for row in A]

def diff(A,B,p):
    return [[(x-y)%p for x,y in zip(row,col)] for row,col in zip(A,B)]

def comm(A,B,p):
    return diff(mm(A,B,p),mm(B,A,p),p)

def eye(p):
    return [[int(i==j) for j in range(p)] for i in range(p)]

def companion(p,a):
    return residual([0,1]+[0]*(p-2),a,p)

def expo(p,a):
    M=residual(carry(p,a),a,p)
    A=eye(p)
    S=eye(p)
    for j in range(1,p):
        A=mm(A,M,p)
        k=pow(-a*j,-1,p)
        A=[[k*x%p for x in row] for row in A]
        S=[[(x+y)%p for x,y in zip(r,s)] for r,s in zip(S,A)]
    return [[a*x%p for x in row] for row in S]

def point_count(p,x):
    return 1+sum(sum(1 for y in range(p) if (y*y-t*(t-1)*(t-x))%p==0) for t in range(p))

def direct(p,a,b):
    f=carry(p,a)
    g=carry(p,b)
    F=residual(f,a,p)
    G=residual(g,b,p)
    L=residual(f,0,p)
    U=diff(residual(g,1,p),residual(g,0,p),p)
    C=comm(L,U,p)
    assert rank(C,p)==p-1
    assert comm(F,G,p)==[[(b-a)*t%p for t in row] for row in C]
    qq=Q(p,a)
    assert not any(conv(qq,f,p)[(p+1)//2:p])
    h=conv(qq,Q(p,b),p)
    assert rank([[x] for x in h],p)==1
    assert all(not sum(x*y for x,y in zip(h,row))%p for row in C)
    if a!=b:
        x=a*pow(b,-1,p)%p
        assert (val(h,a,p)==0)==(val(h,b,p)==0)
        assert (val(h,a,p)==0)==((p+1-point_count(p,x))%p==0)
        return int(val(h,a,p)==0)
    return 0

def combinations_test(p,rng):
    for _ in range(25):
        a,b=(rng.randrange(1,min(5,p)) for _ in range(2))
        def mixture(m):
            E=[carry(p,x) for x in rng.sample(range(1,p),m)]
            coeffs=[rng.randrange(1,p) for x in E]
            return [sum(c*x[i] for c,x in zip(coeffs,E))%p for i in range(p)]
        F,G=mixture(a),mixture(b)
        M=comm(residual(F,0,p),residual(G,1,p),p)
        k=max(0,p+1-a-b)
        assert rank([r[:k] for r in M],p)==k

def main():
    rng=Random(34421)
    for p in primes(3,43):
        for a in range(1,min(5,p)):
            assert expo(p,a)==companion(p,a)
        aa=list(product(range(1,p),repeat=2)) if p<=17 else [(1,b) for b in range(1,p)]
        count=sum(direct(p,a,b) for a,b in aa)
        combinations_test(p,rng)
        print("PASS p",p,"pairs",len(aa),"supersingular ratios with multiplicity",count,
              "and 25 mixture ranks")
if __name__=="__main__":
    main()
