"""Exact integer checks for the normalized six-factor sharp inequality."""
from fractions import Fraction
from math import gcd, prod
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def sieve(limit):
    r = [1] * (limit + 1)
    for p in range(2, limit+1):
        if r[p] == 1:
            for j in range(p,limit+1,p):
                r[j] *= p
    return r


def verify(bound):
    rad = sieve(5*bound)
    total = strict = relaxed = 0
    best, second = Fraction(), Fraction()
    ties, next_ties = [], []
    for m in range(1,bound+1):
        for n in range(1,bound+1):
            if gcd(m,n) != 1:
                continue
            total += 1
            L = [n,m,m+n,m+2*n,2*m+3*n,m+3*n]
            s,t,w = n*L[4],m*L[3],L[2]*L[5]
            g = gcd(s,t)
            assert w == s+t and s*t*w == prod(L)
            assert g == (3 if m%3 == 0 else 1)
            x,y = s//g,t//g
            assert gcd(x,y) == 1 and (x*y*(x+y))%3 == 0
            assert x*x+x*y+y*y == (((m+n)**2+(m+n)*n+n*n)//g)**2
            joined = 1
            for z in L:
                joined = joined*rad[z]//gcd(joined,rad[z])
            rr = prod(rad[z] for z in L)
            assert rr == 2*g*g*joined
            E = prod(z//rad[z] for z in L)
            assert 2*E*joined == g*x*y*(x+y)
            err = {i for i,z in enumerate(L) if z != rad[z]}
            if len(err) <= 1:
                strict += 1
            small = 0 if n <= m else 1
            if len(err - {small}) > 1:
                continue
            relaxed += 1
            score = Fraction((x+y)**2,joined)
            if score >= best:
                if score > best:
                    ties = []
                best = score
                ties.append((m,n))
            assert 15*(x+y)**2 <= 32*joined
            power = lambda a: a & (a-1) == 0
            condition = (m,n)==(2,1) or (m==1 and (power(3*n+1) or power(3*n+2)))
            assert condition == (score>1), (m,n,L,score)
            if score>1 and x+y<=1398101:
                print("Miss", m,n,x,y,x+y,joined,score)
            if min(m,n) > 1:
                assert (x+y)**2 <= joined
            if m+n > 2:
                assert 10*(x+y)**2 <= 21*joined
                if score >= second:
                    if score > second:
                        next_ties = []
                    second = score
                    next_ties.append((m,n))
    print("Coprime pairs in the positive box of side",bound,total)
    print("Five squarefree factors",strict)
    print("Pairs satisfying (S)",relaxed)
    print("Maximum", best, ties)
    print("Maximum for m+n>2", second, next_ties)
    assert best == Fraction(32,15) and ties == [(1,1)]
    assert second == Fraction(21,10) and next_ties == [(1,2)]
    print("PASS")


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv)>1 else 1000)
