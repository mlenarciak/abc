#!/usr/bin/env python3
"""Finite arithmetic checks for the enlarged determinant."""
from math import comb
from fractions import Fraction


def label_pairs():
    A = 100003
    q, qp = 99991, 99707
    # Primality is checked independently of compatibility.
    for p in (A,q,qp):
        assert min(p%n for n in range(2,int(p**.5)+1))>0
    M = 16
    g, gp = [0,5,9,12,14], [0,1,2,4,8]
    found = [[] for _ in g]
    for j in range(1,A//4):
        for i,(u,v) in enumerate(zip(g,gp)):
            a = (M*q*j+A*u+A//2)//A
            b = (M*qp*j+A*v+A//2)//A
            if (a%M==0 and b%M==0 and 4*abs((a-u)*A-M*q*j)<=A
                    and 4*abs((b-v)*A-M*qp*j)<=A):
                found[i].append((j,a-u,b-v))
    assert min(map(len,found))>0, list(map(len,found))
    print("two-prime visits", list(map(len,found)))
    D, W = 10000, 2000
    for hit in found:
        for j,v,vp in hit:
            assert 4*abs(M*q*j-A*v)<=A and 4*abs(M*qp*j-A*vp)<=A
            assert 4*D*abs(qp*v-q*vp)<qp*M*W


def enlarged_taylor():
    cases = 0
    for q in (2,3,5,7,11):
        for D in (17,23,61):
            acut = max(1,D//q//2)
            for h in range(1,9):
                for e in range((q*h+1)//2, q*h+3):
                    for d in range(1,D+1):
                        for a in range((2*d+q-1)//q+1):
                            v = max(0,d-q*a,(2*d-q*a+1)//2 if a>=acut else 0)
                            assert q*a+v>=d and (a<acut or q*a+2*v>=2*d)
                            assert e*a+h*v+acut*max(0,q*h-e)>=d*h
                            cases += 1
    print("signed terms after enlargement",cases)


def extra_ratio():
    # The row bound applies whenever a_*/(D/q)=z/r.
    for r in (12,40,130):
        q, D = 7,7*8*r
        for z in (2,4,10):
            a0 = 8*z
            extra = sum(comb((2*D-q*a-1)//2+r,r)
                        for a in range(a0,2*D//q))
            assertion = Fraction(extra,comb(D-1+r,r))
            envelope = Fraction(2*D,q)*Fraction(D+r-a0*q//2,D+r)**r
            assert assertion<=envelope
    print("extra-row envelopes checked")


if __name__=="__main__":
    label_pairs()
    enlarged_taylor()
    extra_ratio()
    print("PASS")
