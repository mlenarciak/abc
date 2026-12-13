#!/usr/bin/env python3
"""Finite arithmetic, orientation, profile and kernel checks for the paper."""
from math import gcd,prod,log,pi,sin
from cmath import exp
from random import Random
from itertools import combinations
from collections import defaultdict, Counter

def check(pred):
    if not pred: raise ArithmeticError('failed orientation check')
def le(a,b):check(a<=b+1e-8)
def close(a,b):check(abs(a-b)<1e-8)
def D(x,y):return tuple(max(a-b,0) for a,b in zip(x,y))
def H(a):
    s=sum(a)
    return sum(x/s*log(s/x) for x in a if x)
def entropy(w):return H(list(Counter(w).values()))
def profile(B,n,Q):
    rho=[];mu=[];gm=[]
    for i in range(n):
        sub=defaultdict(list)
        for x in B: sub[x[:i]].append(x[i])
        def avg(f):return sum(len(R)*entropy(f(y) for y in R) for R in sub.values())/len(B)
        h=avg(lambda y:y)
        f=[avg(lambda y:max(y-a,0)) for a in range(Q)]
        g=[avg(lambda y:max(a-y,0)) for a in range(Q)]
        close(h,f[0]);close(0,f[-1])
        for a,b in zip(f,g):le(h,a+b)
        r=[0]+[f[i]-f[i+1] for i in range(Q-1)]
        le(0,min(r));close(sum(r),h)
        rho.append(r);gm.append(g)
        cnt=Counter(x[i] for x in B)
        mu.append([cnt[j]/len(B) for j in range(Q)])
    close(sum(map(sum,rho)),log(len(B)))
    return rho,mu,gm
def U(C,F):
    return sum(sum(x*y for b,x in enumerate(r) for a,y in enumerate(p) if b>a)
               for r,p in zip(C[0],F[1]))
def fourier(Q):
    phase=[exp(pi*1j*j/Q) for j in range(2*Q)]
    T=[int(1<=j<=Q) for j in range(2*Q)]
    coeff=[sum(t*phase[(-a*j)%(2*Q)] for j,t in enumerate(T))/(2*Q) for a in range(2*Q)]
    nu=0.5+sum(1/sin(pi*k/(2*Q)) for k in range(1,2*Q,2))/(2*Q)
    close(nu,sum(map(abs,coeff)))
    for a in range(2*Q):
        close(T[a],sum(y*phase[(a*j)%(2*Q)] for j,y in enumerate(coeff)))
    return nu
def binary(rows):
    F={x&~y for y,x in combinations(rows,2)}
    check(0 not in F)
    c={0:1}
    for T in sorted(F,key=int.bit_count):
        c[T]=-sum(v for S,v in c.items() if S&T==S)
    for i,X in enumerate(rows):
        for j,Y in enumerate(rows[:i+1]):
            check(sum(v for T,v in c.items() if T&X==T and not T&Y)==(i==j))
    check(len(rows)<=len(c))
def blocks(B,Q):
    n=len(B[0][0]);m=len(B);l=len(B[0]);nu=fourier(Q)
    rows=[x for b in B for x in b]
    V={D(x,y) for y,x in combinations(rows,2)}
    F=[profile(b,n,Q) for b in B]
    skew=0
    for k,j in combinations(range(m),2):
        u,v=U(F[j],F[k]),U(F[k],F[j])
        c=sum(entropy(D(x,y) for x in B[j]) for y in B[k])/l
        d=sum(entropy(D(x,y) for y in B[k]) for x in B[j])/l
        le(u,c);le(c,log(len(V)))
        le(log(l)-v,d);le(d,log(len(V)))
        skew+=(u-v)/(j-k)
    le(abs(skew),pi*m*n*log(Q)*nu)
    le(log(len(rows)),2*log(len(V))+2*(pi*nu*n*log(Q))**.5+3)
def arith(primes,H,q,den):
    # Rational test c/b <= 1+1/den, stronger than log(c/b)<=1/den.
    words={1:()}
    for p in primes:
        tmp={}
        for a,x in words.items():
            b=a;j=0
            while b<=H:
                tmp[b]=x+(j,);j+=1;b*=p
        words=tmp
    clusters=defaultdict(list)
    for b,c in combinations(sorted(words),2):
        if gcd(b,c)==1 and (c-b)%q==0 and (c-b)*den<=b:
            clusters[c].append(b)
    count=0
    for c,S in clusters.items():
        for v,w in combinations(S,2):
            h=gcd(w,v)
            check(v//h in clusters[w//h])
            check(prod(p**e for p,e in zip(primes,D(words[w],words[v])))==w//h)
            count+=1
    return count
rng=Random(513513)
for Q in range(2,90):fourier(Q)
for Q in range(2,9):
    for sample in range(8):
        n=8;m=7;l=6
        words=[]
        while len(words)<m*l:
            v=tuple(rng.randrange(Q) for i in range(n))
            if v not in words:words.append(v)
        if sample%2:words.sort(reverse=(sample%4==1))
        blocks([words[i:i+l] for i in range(0,m*l,l)],Q)
for n in range(2,11):
    X=[x for x in range(1<<n) if x.bit_count()==n//2]
    rng.shuffle(X);binary(X[:50])
for n in range(2,8):binary(list(range(1<<n)))
print('PASS  88 Fourier tables, 56 ordered lists, 15 binary rank constructions')
s=sum(arith([3,5,7,11,13,17,19],10**5,q,r) for q,r in ((2,1),(4,2),(8,3),(16,1)))
check(s>100)
print('PASS ',s,'cluster reductions with exact integer arithmetic')
