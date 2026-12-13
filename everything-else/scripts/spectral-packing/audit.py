#!/usr/bin/env python3
"""Independent algebraic checks for the two interpolation tables and trial data.
The full continuum bound still requires running the accompanying C++ verifier.
"""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from math import comb,factorial,prod
import re
def require(pred):
    if not pred: raise ValueError('inconsistent certificate')
scale=1<<44
w=Path('weights.txt').read_bytes()
require(sha256(w).hexdigest()=='f5e4b735baa53cf5a00729def17b80d6677d36917a2080417ea986f4164d56dc')
rows=[list(map(int,r.split())) for r in w.splitlines()]
require(rows[0]==[96,64,11,27] and len(rows)==705)
def expup(x):
    # Positive x<=20. Geometric bound beyond term 120.
    require(0<=x<=20)
    return sum(Q(x)**i/factorial(i) for i in range(120))+Q(6,5)*Q(x)**120/factorial(120)
qr=[expup(Q((2*j+3)*22,4096)) for j in range(96)]
for row in rows[1:]:
    require(len(row)==96)
    require(sum(map(abs,row))<=12*2**27)
    require(sum(abs(x)*y for x,y in zip(row,qr))<=19*2**27)
print('Verified all 704 rows and both growth inequalities')
s=Path('coeff.inc').read_text()
def extract(s):return [tuple(int(x) for x in r) for r in re.findall(r'\{(-?\d+),(-?\d+)\}',s)]
def check(n,sub,title):
    p=extract(s.split('const I '+title)[1].split(';')[0])
    require(len(p)==n*((n-1)*sub+1))
    # Degree-d monomials in a cell with endpoints u and v have Bernstein
    # coefficient j equal to the expected product of a d-subset drawn from
    # n-1 labels, j with weight v and the others with weight u.
    for k in range(sub):
        for j in range(n):
            pos=(k*(n-1)+j)*n
            data=p[pos:pos+n]
            require(all(0<=hi-lo<=1 for lo,hi in data))
            for d in range(n):
                y=Q(sum(comb(j,i)*comb(n-1-j,d-i)*k**(d-i)*(k+1)**i
                        for i in range(d+1)),comb(n-1,d)*sub**d)
                lo=0;hi=0
                for i,(l,h) in enumerate(data):
                    t=(1-n//2+i)**d
                    lo+=min(t*l,t*h);hi+=max(t*l,t*h)
                require(lo<=y*scale<=hi)
    print('Verified Bernstein reproduction through degree',n-1,'on',sub,'subcells')
check(24,1,'ang')
check(14,4,'freq')
# The trial-independent interpolation remainders.
def nodal(n):
    return Q(factorial(n),2**n*factorial(n//2))**2
pi,th,xi=extract(s.split('const I ang')[0])
piupper=Q(pi[1],scale)
require(pi[0]*4096>12866*scale)
require(Q(pi[1],scale)<Q('3.14159265359'))
require(7*expup(19)*nodal(24)/22**24<=Q(th[1],scale))
require(2*expup(12)*nodal(14)*(piupper/64)**14<=Q(xi[1],scale))
require(sum([6433-64]+[64]*8)==6881)
require(Q(6782828743808,scale)<Q(9639,25000)<4*sum(Q(1,(2*k+1)*3**(2*k+1)) for k in range(8))-1)
print('Verified interpolation error budgets and final rational comparisons')

ln2up=2*sum(Q(1,(2*k+1)*3**(2*k+1)) for k in range(16))+Q(3,3**33)
require(Q(9639,25000)+ln2up-1<Q('0.0787072'))
print('Verified the derived upper estimate Gamma_* < 0.0787072')
x=Q(9639,25000)
u=sum(x**j/factorial(j) for j in range(17))+2*x**17/factorial(17)
require(u<min(Q(10**6,680069),Q(68596**2,32*10**8)))
print('Verified path thresholds d > 0.680069 and a < 6.8596')
