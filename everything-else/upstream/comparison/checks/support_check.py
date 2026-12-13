"""Exact integer checks for the disjoint-support construction."""

from collections import Counter
from math import gcd, isqrt


def chirp(m):
    # Phases are exponents of exp(pi*i/m).
    alpha = 1 if m % 2 == 0 else 2
    def phase(x):
        return alpha*x*x % (2*m)
    assert all(phase(x+m)==phase(x) for x in range(m))
    for h in range(1,m):
        histogram=Counter((phase(x+h)-phase(x))%(2*m) for x in range(m))
        g=gcd(m,h)
        # Uniform on a coset of a nontrivial cyclic subgroup, hence sum zero.
        assert histogram=={(phase(h)+2*g*i)%(2*m):g for i in range(m//g)}
        assert len(histogram)>1


def check(q,s):
    k=q+1
    t=q*s
    n=k*t*t
    for y in range(q):
        assert {(y+i)%q for i in range(1,k)}==set(range(q))
    assert q//2>=1 and q-q//2>=1
    base=q*k**12*t**28
    z=isqrt(base)
    Q=k*t*(z+1+int(z*z!=base))
    assert Q%(k*t)==0 and Q//(s*q)%k==0
    M=Q**q//(k*t)+2*Q**(q-1)
    a=k*t*(Q*Q-2*n**8)
    b=n**8*Q
    assert a>0 and a*a>=q*b*b
    assert n**160<=M and M*M<n**(15*k-16)
    assert M*M*k**k>=n**(15*k-16)*q**q


if __name__=="__main__":
    for m in range(1,70):
        chirp(m)
    for q in range(22,67):
        for s in (1,2,3):
            check(q,s)
    print("PASS: chirp autocorrelations at orders 1 through 69")
    print("PASS: support and parameter inequalities at 135 choices, k = 23 through 67")
