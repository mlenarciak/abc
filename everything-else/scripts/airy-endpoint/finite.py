#!/usr/bin/env python3
"""Directed rational checks for the finite examples in the paper.

The larger value log A > 1.07849108 uses the 64-dimensional trial
from Spectral projections for packing cross-polytopes, Section 7.
The scalar example log A >= 1 is proved in this paper.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

def require(pred):
    if not pred:
        raise ArithmeticError('failed certificate')

def trial():
    p=[0,10**6,1007857,415931,123876,6387,3521,-239]
    d=[(i+1)*p[i+1]-p[i] for i in range(len(p)-1)]+[-p[-1]]
    def mean(a,k):
        return sum(u*v*Q(factorial(i+j+k),2**(i+j+k+1))
              for i,u in enumerate(a) for j,v in enumerate(a))
    a=Q(83,100)
    mass=mean(p,0)
    mu=a*mean(p,1)/mass
    energy=mean(d,0)/(mass*a*a)
    result=mu+8*energy
    require(result==Q(289884696638981674383,61991227476470643880))
    require(result<Q('4.67623'))
    print('Exact trial value',result,'< 4.67623')
    return mu,energy

def floor(x):
    return x.numerator//x.denominator
def ceil(x):
    return -floor(-x)
def reducedLog(y):
    require(1<=y<=2)
    u=Q(y-1,y+1)
    # log(y) = 2 atanh(u), 0 <= u <= 1/3.
    a=2*sum(u**(2*j+1)/(2*j+1) for j in range(20))
    b=a+2*u**41/(41*(1-u*u))
    grid=1<<72
    return Q(floor(grid*a),grid),Q(ceil(grid*b),grid)
L2,U2=reducedLog(Q(2))

def logs(x):
    x=Q(x)
    require(x>0)
    h=x.numerator.bit_length()-x.denominator.bit_length()
    if x< Q(2)**h:h-=1
    a,b=reducedLog(x/Q(2)**h)
    return (a+min(h*L2,h*U2),b+max(h*L2,h*U2))
def lo(x):return logs(x)[0]
def hi(x):return logs(x)[1]
def primes(limit):
    sieve=bytearray([1])*(limit+1)
    for i in range(2,isqrt(limit)+1):
        if sieve[i]:
            sieve[i*i::i]=bytearray((limit-i*i)//i+1)
    return [p for p in range(3,limit+1,2) if sieve[p]]
def weights(ps,n):
    # Concavity gives an upper bound on the sum on each consecutive block.
    require(len(ps)>=n)
    j=0;s=0
    while j<n:
        k=min(n,j+1+j//16)
        u=Q(sum(ps[j:k]),k-j)
        h=hi(u)
        s+=(k-j)*(h+hi(h))
        j=k
    return s
def trial_score(ps,n,X,W,Y,logA,target_score,target_excess,mu,energy):
    d=n+1
    require(n**3>2*X)
    g=weights(ps,n)
    # upper bound on log C_d accounting for the shape in Theorem 1
    U=d*hi(1+8*energy/W**2)+U2+1+hi(energy)/2+hi(32*d+mu*W)-lo(W)+mu*W
    # S={2}
    score=d*(1+logA+lo(X))-(d+1)*hi(d+1)-hi(2*X*n**3)-g-2*U2-U
    require(score>target_score)
    require((Y*lo(X))**2>Q(target_excess)**2*X)
    # exp(t)-1 >= exp(t)/2 if t >= log 2
    require(score-Y>U2)
    pair_log=score-Y-2*U2
    print('n',n,'X',X,'p_n',ps[n-1],'Y',Y,'log A >=',logA)
    print('  B >',floor(score),'log pairs >',floor(pair_log),
          'E log H / sqrt(H) >',target_excess)
    if n==375000:
        # Q <= 2X and pi*nu_Q <= pi+2+log Q <= 6+log Q.
        # Check 2 sqrt(pi n nu_Q log Q)+3 < 41100 using only pi<4.
        L=hi(2*X)
        require(4*n*L*(6+L)<(41100-3)**2)
        require(pair_log>53200 and pair_log-41100>3*4000)
        print('  log distinct heights > 4000')
    else:
        require(pair_log>(8 if logA==1 else 65))

if __name__=='__main__':
    mu,energy=trial()
    p=primes(5500000)
    require(p[1999]==17393 and p[374999]==5410127)
    gamma=Q('0.07849108')
    lower=sum((1+gamma)**j/factorial(j) for j in range(25))
    require(lower>Q('2.9402396') and 16*lower>Q('6.85885')**2)
    trial_score(p,2000,10**8,13,4000,Q(1),4009,'7.36',mu,energy)
    trial_score(p,2000,10**8,13,4100,1+gamma,4166,'7.55',mu,energy)
    trial_score(p,375000,10**13,72,730000,1+gamma,783289,'6.91',mu,energy)
    print('PASS  All rational inequalities')
