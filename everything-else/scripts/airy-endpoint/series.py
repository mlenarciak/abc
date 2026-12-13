#!/usr/bin/env python3
"""Check all asymptotic coefficients by rational polynomial arithmetic.

Here q=1/y, t=log y.  At the needed orders each coefficient is a
polynomial in t of degree at most four.  Checking seven distinct t's
also tests combinations in the logarithms and square roots.
"""
from fractions import Fraction as Q
import math
def require(pred):
    if not pred:
        raise ArithmeticError('series check failed')
class Row(tuple):
    """Truncated power series O(q^5)."""
    def __new__(cls,*a):
        return tuple.__new__(cls,(tuple(map(Q,a))+(Q(0),)*5)[:5])
    def __add__(s,x):
        if not isinstance(x,Row): x=Row(x)
        return Row(*(a+b for a,b in zip(s,x)))
    __radd__=__add__
    def __neg__(s):return Row(*(-a for a in s))
    def __sub__(s,x):return s+-x
    def __rsub__(s,x):return -s+x
    def __mul__(s,x):
        if not isinstance(x,Row): x=Row(x)
        return Row(*(sum(s[i]*x[k-i] for i in range(k+1)) for k in range(5)))
    __rmul__=__mul__
    def __pow__(s,n):
        if n<0:return s.inv()**(-n)
        r=Row(1)
        for i in range(n):r=r*s
        return r
    def __truediv__(s,x):
        if isinstance(x,Row):return s*x.inv()
        return s*(1/Q(x))
    def __rtruediv__(s,x): return s.inv()*x
    def inv(s):
        require(bool(s[0]))
        r=Row(1/s[0])
        for i in range(3):r=r*(2-s*r)
        require(s*r==Row(1))
        return r
    def log(s):
        require(s[0]==1)
        return sum((-1)**(j+1)*(s-1)**j/j for j in range(1,5))
    def exp(s):
        require(s[0]==0)
        return sum(s**j/math.factorial(j) for j in range(5))
    def sqrt(s):
        r=(s.log()/2).exp()
        require(r*r==s)
        return r
    def eq(s,x):
        # Coefficients through q^2 inclusive.
        require(s[:3]==x[:3])
q=Row(0,1)
def exponent(y,t):
    """Input y is q times the log argument. Output q B(y/q)."""
    u=t+y.log()
    return y+q*(u-Q(3,2))+q*q*(u-Q(29,8))/y
for t in range(-2,5):
    # Cipolla through first inverse power.  Compute g(y)-y-2t.
    a=1+(t-1)*q+(t-2)*q*q
    lp=t+a.log()
    g=lp-t+(1+q*lp).log()
    g.eq(Row(0,2*t-1,-t*t+3*t-Q(7,2)))
    # Average g(y+r) for r=log(i/n).  The moments are (-1)^j j!.
    # Use three exact quadrature weights for the quadratic jets in r.
    avg=Row()
    for r,weight in [(0,Q(1,2)),(-2,Q(1,2))]:
        y=1+r*q; u=t+y.log()
        a=y+(u-1)*q+(u-2)*q*q/y
        lp=t+a.log()
        avg+=weight*(r+lp-t+(y+q*lp).log())
    avg.eq(Row(-1,2*t-3,-t*t+5*t-Q(17,2)))
    Ln=((avg+1)/2).exp() # q times L_n.
    Ln.eq(Row(1,t-Q(3,2),t-Q(25,8)))
    for beta in range(-3,4):
        # n/N = e^(-beta*q).
        y=1-beta*q*q
        u=t+y.log()
        mul=(-beta*q+(beta*q).exp()-1).exp()
        Ln=y+q*(u-Q(3,2))+q*q*(u-Q(25,8))/y
        (mul*Ln).eq(Row(1,t-Q(3,2),t-Q(25,8)-beta+Q(beta**2,2)))
    B=exponent(Row(1),t)
    Z=2*(1+q*(t+B.log()))
    (2*B).eq(Z-3*q-Q(17,2)*q*q/Z)
    a=1-q*(t+1)
    y=1-2*q*(t+a.log())
    B=exponent(y,t)
    B.eq(Row(1,-t-Q(3,2),t-Q(13,8)))
    (a*a/(2*a*a-B*B).sqrt()).eq(Row(1,-t-Q(3,2),t-Q(9,8)))
    B=exponent(1-q*q,t)
    (B*(-q).exp()/(2*(-q).exp()-1).sqrt()).eq(Row(1,t-Q(3,2),t-Q(33,8)))
print('PASS  Prime means, tilted prime count, height, K and s_m coefficients')
