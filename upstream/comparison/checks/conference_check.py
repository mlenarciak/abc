"""Exact coefficient and parameter checks for the cyclotomic rank example.

Uses only the Python standard library. The field F_{p^2} is represented
by pairs (x,y) with w^2=N for a chosen nonsquare N. The character trace
phase is an integer exponent of xi=e^{pi i/(p+1)}, and None means zero.
The autocorrelation and DFT energy tests use integer polynomials.
"""
from fractions import Fraction
from math import gcd, isqrt, log


def prime_factors(n):
    out = []
    m = 2
    while m*m <= n:
        if n % m == 0:
            out.append(m)
            while n % m == 0:
                n //= m
        m += 1
    if n > 1:
        out.append(n)
    return out


def primitive(p):
    def chi(a):
        a %= p
        return 0 if a == 0 else (1 if pow(a,(p-1)//2,p) == 1 else -1)

    nu = next(i for i in range(2,p) if chi(i) == -1)
    def mul(a,b):
        x,y = a
        z,w = b
        return (x*z+nu*y*w)%p,(x*w+y*z)%p

    def power(g,j):
        a = (1,0)
        while j:
            if j%2:
                a = mul(a,g)
            j //= 2
            g = mul(g,g)
        return a

    order = p*p-1
    factors = prime_factors(order)
    g = next((x,y) for x in range(1,p) for y in range(1,p)
             if all(power((x,y),order//l) != (1,0) for l in factors))
    k = p+1
    def phase(j):
        # tau=w, Tr(tau*(x+y*w))=2*nu*y.
        h = chi(2*nu*power(g,j)[1])
        return None if not h else ((k if h < 0 else 0)-j)%(2*k)
    assert all(phase(j)==phase(j+k) for j in range(k))
    return nu,g,[phase(j) for j in range(k)]


def square_det_check(p, t):
    k = p+1
    assert t & (t-1) == 0
    n = k*t*t
    # Q=kt (ceil(Q0/(kt))+1) with Q0=sqrt(k-1)*k^7*t^15.
    b = (k-1)*k**12*t**28
    z = isqrt(b)
    Q = k*t*(z+1+int(z*z != b))
    B = Q**(k-1)//(k*t) + 2*Q**(k-2)
    assert Q%(k*t)==0 and Q**(k-1)%(k*t)==0
    # sqrt(k-1)/(kQt) + 2/Q^2 <= n^(-8).
    E = Fraction(1,n**8) - Fraction(2,Q**2)
    assert E>0 and E**2*k*k*Q**2*t*t>=k-1
    # zeta<=1 and k>(16/15)*(1+20/zeta).
    assert B>=n**160 and B*B<n**(15*k-16)
    # Twice the entropy slack is d*log(A) where A is as below.
    A = Fraction(B*B * k**k, n**(15*k-16)*(k-1)**(k-1))
    assert A>=1
    # log(A)<=A-1. Compare exact rational numerical slack.
    slack = (A-1)*Fraction(t*t,2)
    assert slack <= Fraction(2,k**5*t**12)
    return n,Q,B,slack


def check(p):
    nu,g,v = primitive(p)
    k = p+1
    assert v[0] is None and all(x is not None for x in v[1:])
    # All embeddings at once. Each conjugation permutes powers of xi.
    # Check that the coefficient of xi^j cancels against that of xi^(j+k).
    for h in range(1,k):
        counts = [0]*(2*k)
        for j in range(k):
            a,b = v[(j+h)%k],v[j]
            if a is not None and b is not None:
                counts[(a-b)%(2*k)] += 1
        assert counts[:k]==counts[k:]
    # Independent frequency-by-frequency energy check.
    for u in range(1,2*k):
        if gcd(u,2*k)>1:
            continue
        for ell in range(k):
            exps = [(u*(x+2*ell*j))%(2*k) for j,x in enumerate(v) if x is not None]
            counts = [0]*(2*k)
            for x in exps:
                for y in exps:
                    counts[(x-y)%(2*k)] += 1
            counts[0] -= k-1
            assert counts[:k]==counts[k:]
    if p==23:
        n,Q,B,slack = square_det_check(p,2)
        print(f"q={p}, k={k}, N={nu}, primitive g={g}, n={n}, Q={Q}")
        print("phases",v)
        print("certified entropy slack below",format(float(slack)*1.01,".6g"))
        zeta=160*log(n)/log(B)
        print(f"illustration only: zeta={zeta:.10f}, limiting bound={16/15*(1+20/zeta):.10f}")
    for t in (2,4,8,16,128):
        square_det_check(p,t)


if __name__=="__main__":
    for p in (23,29,31,37,41,43):
        check(p)
    print("PASS for six prime fields and thirty parameter choices")
