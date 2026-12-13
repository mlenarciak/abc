#!/usr/bin/env python3
"""Arithmetic tests of finite ingredients in the quadratic correction and rough partitions.

These tests do not certify the asymptotic sieve or determinant estimates.
"""
from fractions import Fraction as F
from math import exp, gcd, isqrt


def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))


def square_sign(p, a):
    v=pow(a,(p-1)//2,p)
    assert v in (1,p-1)
    return 1 if v==1 else -1


def correction(p, inert):
    if inert:
        a=next(j for j in range(2,p) if square_sign(p,j)==-1)
        assert prime(a)
    else:
        a=next(j for j in (2,3,6) if square_sign(p,j)==1)
        root=next(j for j in range(1,p) if j*j%p==a)
    # Large finite test box. The proof uses a much smaller exponent for T.
    T=isqrt(p-1)//2
    reps=set()
    for x in range((T+1)//2,T+1):
        for y in range(1,T+1):
            if 16*a*y*y>T*T:
                break
            if 64*a*y*y<T*T or gcd(x,y)!=1:
                continue
            d=x*x-a*y*y
            assert 0<d<T*T<p
            # (x+y√a)/(x-y√a) = u+v√a mod p.
            u=(x*x+a*y*y)*pow(d,-1,p)%p
            v=2*x*y*pow(d,-1,p)%p
            assert (u*u-a*v*v)%p==1
            if inert:
                key=(u,v)
                # (u+v√a)^p=(u-v√a) at an inert prime.
                assert pow(a,p//2,p)==p-1
            else:
                key=(u+root*v)%p
                assert (key*(u-root*v))%p==1
            assert key not in reps
            reps.add(key)
    return len(reps)


def rough():
    checked=0
    for j in range(1,10001):
        t=F(j,10000)
        k=1//t
        if t<=F(1,2) and (t<=F(1,3) or t>F(3,8)):
            assert k*t>=F(3,4)
        if t<=F(1,2) or t>F(2,3):
            assert k*t>=F(2,3)
        assert k*t>=F(1,2)
        checked+=1
    return checked


def exponents():
    S=exp(0.5)
    gain=1/6-1/(8*S)
    upper=.5+(.5-gain)/(1+2*S)
    assert F(7,12)<upper<F(3,5)
    assert .5+5/(12*(1+2*S))<F(3,5)
    for j in range(40001):
        a=j/1000
        theta=3/8 if a<=1 else 1/3 if a<1.5*S else .25 if a<2*S else gain
        value=min(1.5*a,.5*a+1-theta)/(1+a)
        assert value<=upper+1e-14
    return gain, upper


if __name__=="__main__":
    ps=[p for p in range(50000,50300) if prime(p)]
    values=[sum(correction(p,inert) for p in ps) for inert in (False,True)]
    print("Coprime-pair injections at",len(ps),"primes, split and inert sizes",values)
    print("Dyadic inequalities checked:",rough())
    print("Gain and exponent:",exponents())
    print("PASS")
