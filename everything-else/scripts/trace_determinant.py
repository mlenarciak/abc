"""Finite checks for the determinant and conductor bounds in Note 110.

Exercises grid rank modulo a fixed independent prime, homogeneous determinant
expansion including nonunit residues, signed ideal-floor accounting, double-root
normalizations, and exact exponent arithmetic. No external dependencies.
"""
from itertools import product
from fractions import Fraction as F
from math import comb, floor, e, sqrt
from random import Random

if not __debug__:
    raise RuntimeError("The arithmetic checks require Python assertions.")

rng=Random(621212)
P=1000003

def rank(rows):
    pivots={}
    for raw in rows:
        a=[v%P for v in raw]
        for j,c in enumerate(a):
            if not c: continue
            if j in pivots:
                b=pivots[j]
                for k in range(j,len(a)):
                    a[k]=(a[k]-c*b[k])%P
            else:
                inv=pow(c,-1,P)
                pivots[j]=[x*inv%P for x in a]
                break
    return len(pivots)

def simplex(n,k):
    if n==0:
        yield ()
    else:
        for i in range(k+1):
            for v in simplex(n-1,k-i):
                yield (i,)+v

def grid(r,q,C,v):
    D,K=C*q,(C+1)*q
    V=[]
    for y in simplex(r,K):
        t=sum(a*b for a,b in zip(v,y))
        for x in range(-(t//(r*q)),(K-1-t)//(r*q)+1):
            assert 0<=r*q*x+t<K
            V.append((x+(K+1)//2,y))
    S=sorted(set(V+[(n+1,y) for n,y in V]))
    assert all(n>=0 for n,y in S)
    rows=[]
    Aidx=[(a,b) for a in range(C) for b in simplex(r,D-1-q*a)]
    Bidx=list(simplex(r,(D-1)//2))
    def choose(y,b):
        ans=1
        for yy,bb in zip(y,b):
            ans*=comb(yy,bb)
        return ans
    for a,b in Aidx:
        rows.append([comb(n,a)*choose(y,b) for n,y in V])
    assert rank(rows)==len(rows)
    rows=[]
    for a,b in Aidx:
        rows.append([comb(n,a)*choose(y,b) for n,y in S])
    # T_0=T_* is intentional. All T values are 5 mod 25, hence nonunits.
    Tstar=5
    T=[5+25*i for i in range(r)]
    z=1+25**q
    for b in Bidx:
        row=[]
        for n,y in S:
            u=choose(y,b)
            if u:
                u*=pow(z,n,P)*pow(Tstar,K-sum(y),P)
                for i in range(r):
                    u*=pow(T[i],y[i]-b[i],P)
            row.append(u%P)
        rows.append(row)
    assert rank(rows)==len(rows)
    for _ in range(10):
        n,y=rng.choice(S)
        b=rng.choice(Bidx)
        if any(yy<bb for yy,bb in zip(y,b)):
            continue
        lhs=z**n*Tstar**(K-sum(y))*choose(y,b)
        for i in range(r):
            lhs*=T[i]**(y[i]-b[i])
        total=low=0
        for a in range(n+1):
            for nu in product(*(range(bb,yy+1) for yy,bb in zip(y,b))):
                term=comb(n,a)*choose(y,nu)*choose(nu,b)*(z-1)**a*Tstar**(K-sum(nu))
                for i in range(r):
                    term*=(T[i]-Tstar)**(nu[i]-b[i])
                total+=term
                if q*a+sum(nu)<D:
                    low+=term
        assert lhs==total
        assert (lhs-low)%25**(D-sum(b))==0
    return len(V),len(S),len(rows)

cases=[]
for r,q,C in [(2,2,2),(2,2,3),(2,2,4),(2,2,6),(2,3,3),(3,2,2),(3,2,3)]:
    choices=[[x for x in range(-(r*q//2),r*q//2+1) if x%r==i] for i in range(r)]
    allv=list(product(*choices))
    samples=allv if C<=3 and r==2 else [allv[0],allv[-1]]
    for v in samples:
        cases.append(grid(r,q,C,v))
print('PASS rank/expansion cases',len(cases),'largest row count',max(x[2] for x in cases))

for _ in range(1000):
    d=rng.randint(1,12)
    A=rng.randint(4,2000)
    j=rng.randint(1,A//4)
    L=F(j,A)
    powers=[rng.randint(-10**5,10**5) for i in range(8)]
    weights=[rng.randint(1,100) for i in range(8)]
    norm=sum(a*b for a,b in zip(powers,weights))
    Inorm=sum(floor(a*L)*b for a,b in zip(powers,weights))
    c=sum((a*L-floor(a*L))*b for a,b in zip(powers,weights))/d
    H=rng.randint(-1000,1000)
    assert d*(H-c)+L*norm==d*H+Inorm
print('PASS signed ideal-floor identities 1000')

for p in (5,7,11,13,17,19,23,29,31,37,41,43,47):
    for r in range(1,p):
        x=r*r%p
        y=r**3%p
        for t in range(p):
            assert (t**3-3*x*t-2*y-(t+r)**2*(t-2*r))%p==0
print('PASS double and simple roots at 13 small good primes')

theta=.5+.5/(1+sqrt(e))
for k in range(1,10001):
    a=F(k,3000)
    if a<=1:
        target=min(3*a/2,a/2+F(5,6))/(1+a)
        assert target<=F(15,22)
    elif a<sqrt(e):
        target=(a/2+F(7,8))/(1+a)
        assert target<=F(11,16)
    else:
        target=(a/2+1)/(1+a)
    assert float(target)<theta
    assert min(3*a/2,a/2+F(3,4))/(a+1)<=F(9,14)
    if a<1:
        n=floor(1/a)
        assert n*a>=F(1,2)
        if a<=F(1,2) or a>F(2,3):
            assert n*a>=F(2,3)
for k in range(5,80):
    delta=F(1,4)-F(1,k)
    xi=F(1,100*k)
    J=10*k
    width=1+F(J+1,2)+2*xi*(J+1)
    assert 1-xi>2*delta*(1+F(1,J))+width/J/(1-xi)
print('PASS exponents 10000 cases and 75 grid margins')
