#!/usr/bin/env python3
"""Check reciprocal extraction and order separation over finite fields.

Polynomials are sparse dictionaries on x_1,...,x_5, or B,Y_2,...,Y_4.
All substitutions are symbolic. Only the final comparison of the
normalizing scalar in the changed chart evaluates the base parameter.
"""
from functools import lru_cache
from collections import Counter
from math import comb

N=5
ZERO=(0,)*N
stats=Counter()

def add(A,k,c,p):
    x=(A.get(k,0)+c)%p
    if x:A[k]=x
    else:A.pop(k,None)

def accum(A,P,k,p):
    for x,c in P.items():add(A,x,k*c,p)

def times(P,R,p):
    out={}
    for x,c in P.items():
        for y,d in R.items():
            add(out,tuple(a+b for a,b in zip(x,y)),c*d,p)
    return out

@lru_cache(None)
def power(j,a,p):
    """The coefficient of t^j in X(t)^a, X=sum x_i t^i."""
    if a==0:return {ZERO:1} if j==0 else {}
    out={}
    for i in range(1,j+1):
        for x,c in power(j-i,a-1,p).items():
            y=list(x)
            y[i-1]+=1
            add(out,tuple(y),c,p)
    return out

@lru_cache(None)
def subst_digit(j,e,p):
    """e=0 stands for X/(1-X), otherwise (1+X)^e-1."""
    out={}
    for a in range(1,j+1):
        k=1 if e==0 else comb(e,a) if e>0 else (-1)**a*comb(a-e-1,a)
        accum(out,power(j,a,p),k,p)
    return out

@lru_cache(None)
def subst_monomial(x,e,p):
    out={ZERO:1}
    for i,j in enumerate(x,1):
        for _ in range(j):out=times(out,subst_digit(i,e,p),p)
    return out

def subst(P,e,p):
    out={}
    for x,c in P.items():accum(out,subst_monomial(x,e,p),c,p)
    assert out
    return out

@lru_cache(None)
def inv_digit(j,p):
    """The t^j coefficient in 1/(t^-1-B+sum Y_i t^(i-1))."""
    if j<=0:return {}
    if j==1:return {(0,)*(N-1):1}
    out={}
    for i in range(1,j):
        for x,c in inv_digit(j-i,p).items():
            y=list(x)
            y[i-1]+=1
            add(out,tuple(y),c if i==1 else -c,p)
    return out

@lru_cache(None)
def inv_monomial(x,p):
    out={(0,)*(N-1):1}
    for i,j in enumerate(x,1):
        for _ in range(j):out=times(out,inv_digit(i,p),p)
    return out

def reciprocal(P,p):
    """Keys (input degree d', B exponent k, tuple gamma of Y exponents)."""
    out={}
    for x,c in P.items():
        for z,v in inv_monomial(x,p).items():
            add(out,(sum(x),z[0],z[1:]),c*v,p)
    assert out
    return out

def height(R):
    return min(d+2*sum(g) for d,k,g in R)

def cases(p):
    # Tied ordinary degrees 2,4 at digit weight 4.
    A={(1,0,1,0,0):1,(0,2,0,0,0):-1}
    B={(4,0,0,0,0):1}
    yield 11,{4:A,6:B}
    # Tied ordinary degrees 3,5,7 at weight 9.
    H={(1,0,1,0,1):1,(0,1,1,1,0):2,(1,0,0,2,0):-1,
       (0,0,3,0,0):-1,(0,2,0,0,1):-1}
    J=times(A,{(2,0,1,0,0):1},p)
    K={(6,0,1,0,0):1}
    yield 20,{9:H,10:J,11:K}

def changed(degree,Q,chart,p):
    out={}
    def emit(H,pow1,x,c):
        assert min(H,pow1)>=0
        for j in range(pow1+1):
            add(out.setdefault(H+j,{}),x,comb(pow1,j)*c,p)
    for H,P in Q.items():
        for x,c in P.items():
            d=sum(x)
            if chart==0:emit(H,0,x,c)
            elif chart==1:emit(d,H-d,x,c*(-1)**H)
            else:
                for y,a in subst_monomial(x,0,p).items():
                    b=sum(y)
                    emit(H+b-d,degree-H-b,y,c*a*(-1)**(H+b-d))
    return {H:P for H,P in out.items() if P}

def group_bound(P,e,h,p):
    U,V=subst(P,e,p),subst(P,-e,p)
    plus=max(map(sum,U))
    minus=max(map(sum,V))
    R=reciprocal(U,p)
    assert height(R)>=h
    groups={}
    for (d,k,g),c in R.items():
        a=d+k
        groups.setdefault((a,g),{})[k]=c
    for (a,g),A in groups.items():
        db=h-2*sum(g)
        assert max(A)<=a-db
        assert min(A)>=a-plus
        for j in range(max(0,a-minus)):
            assert sum(v*comb(k,j) for k,v in A.items())%p==0
        assert a<=plus+minus-db
        stats["separated groups"]+=1
        stats["nontrivial order at 1"]+=a>minus
        stats["improved input order"]+=db>min(map(sum,P))
    stats["signed power pairs"]+=1
    return R

def shift(T,c,p):
    out={}
    for (k,g),v in T.items():
        terms=[(k,(),v)]
        for i,b in enumerate(g):
            terms=[(u+i*j,beta+(b-j,),a*pow(c,j,p)*comb(b,j))
                   for u,beta,a in terms for j in range(b+1)]
        for u,beta,a in terms:
            add(out,(u,beta),a,p)
    return out

def scaled_top(Q,v,scale,h,p):
    out={}
    for H,P in Q.items():
        for (d,k,g),c in P.items():
            if d+2*sum(g)==h:
                add(out,(k,g),c*pow(v,H,p)*pow(scale,d,p),p)
    return out

def check(p,exps):
    for degree,Q in cases(p):
        T={H:reciprocal(P,p) for H,P in Q.items()}
        h=min(map(height,T.values()))
        assert h in (4,7)
        for chart in range(3):
            C=changed(degree,Q,chart,p)
            for e in exps:
                assert e%p
                R={H:group_bound(P,e,h,p) for H,P in C.items()}
                assert min(map(height,R.values()))==h
                for v in range(1,min(9,p-1)):
                    den=(1+v)%p
                    u=[v,-1-v,-v*pow(den,-1,p)][chart]%p
                    alpha=[1,v*pow(den,-1,p),pow(den,-1,p)][chart]%p
                    base_factor=pow(den,degree,p) if chart==2 else 1
                    # Integer binomial before reducing even in characteristic 3.
                    coeff=((e-1)**2*pow(4*e**2,-1,p)-comb(e,3)*pow(e,-3,p))%p
                    c=coeff*pow(alpha,-2,p)%p
                    rhs=shift(scaled_top(T,u,1,h,p),c,p)
                    rhs={k:b*base_factor%p for k,b in rhs.items()}
                    lhs=scaled_top(R,v,pow(e*alpha,-1,p),h,p)
                    assert lhs==rhs,(chart,p,e,v,lhs,rhs)
                    stats["scaled component sums"]+=1
                    stats["char 3 scaled sums"]+=p==3
                    stats["digit index >= p scaled sums"]+=N>=p

def main():
    check(3,(1,2,4))
    check(5,(1,2))
    check(7,(1,2,3))
    check(43,range(1,22))
    check(79,range(1,38))
    assert stats["improved input order"]>0
    assert stats["nontrivial order at 1"]>0
    for k in sorted(stats):print(f"{k:39} {stats[k]}")
    print("PASS")
if __name__=="__main__":
    main()
