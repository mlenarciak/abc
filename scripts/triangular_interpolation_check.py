#!/usr/bin/env python3
"""Independent rank, finite-difference and phase tests for the triangular interpolation note."""
from fractions import Fraction as F
from math import comb, gcd
from random import Random
from fractional_interpolation_check import Rank, simplex, zbinom


def quotient(g, h, delta, L):
    r, M = len(g)-1, g[-1]
    assert all(t <= h + (1+delta-F(h,M))*p for p,t in zip(g,g[1:]))
    U = h*L+(r+2)*M
    K = int((1+delta)*L+r+2)
    I = list(simplex(r+1,L-1))
    primes = [2,3,5,7,65519]
    groups = {(p,j):Rank(p) for p in primes for j in range(M)}
    remaining = set(groups)
    count = 0
    for y in simplex(r,K):
        shift = sum(s*t for s,t in zip(g,y))
        yparts = [1] * len(I)
        for i,b in enumerate(I):
            for e,h1 in zip(y,b[1:]):
                yparts[i] *= comb(e,h1)
        # Basis u^j (u^M - 1)^a prod(u^{-g_i}Y_i - 1)^nu_i.
        for k in range(min(U,int(M*((1+delta)*L+r+2-sum(y)))+1)):
            t,j = divmod(k+shift,M)
            todo = [p for p in primes if (p,j) in remaining]
            if not todo:
                continue
            row = [comb(t,b[0])*w for w,b in zip(yparts,I)]
            count += 1
            for p in todo:
                R = groups[p,j]
                R.add(row)
                if len(R.basis) == len(I):
                    remaining.remove((p,j))
            if not remaining:
                print(f"quotient g={g} L={L} rank={M*len(I)} fields={primes} columns={count}")
                return M*len(primes)
    raise AssertionError((g,L,remaining))


def test_grid(g, h, delta, D, q, seed):
    r,M = len(g)-1,g[-1]
    assert all(t <= h+(1+delta-F(h,M))*p for p,t in zip(g,g[1:]))
    L = D+q-1
    U = h*L+(r+2)*M
    K = int((1+delta)*L+r+2)+1+q
    rng = Random(seed)
    v = [-k + M*rng.randint(-q,q) for k in g[:-1]]
    basis = [(a,nu) for a in range((D-1)//q+1) for nu in simplex(r,D-1-q*a)]
    beta = list(simplex(r,(D-1)//2))
    p = 65519
    z = 2
    W = [7+2*j for j in range(r)]
    c = 5
    R = Rank(p)
    raw = Rank(p)
    for y in simplex(r,K):
        b = sum(c1*t for c1,t in zip(v,y))
        x0 = -(b//(M*q))
        x1 = (min(U-1,int(M*((1+delta)*L+r+2-sum(y))))-b)//(M*q)
        if x1 < x0:
            continue
        rows = []
        for x in range(x0,x1+2):
            d = x-x0
            assert sum(y)+q*d <= K
            assert d <= h*L/(M*q)+(r+2)/q+1
            n = x+3*K
            assert n>=0
            row = []
            for a,nu in basis:
                t = zbinom(x,a)
                for yi,ni in zip(y,nu):
                    t *= comb(yi,ni)
                row.append(t)
            if x <= x1:
                raw.add(row)
            for be in beta:
                t = pow(z,n,p)*pow(c,K-sum(y),p)
                for yi,bi,wi in zip(y,be,W):
                    t *= comb(yi,bi)*pow(wi,yi-bi,p)
                row.append(t)
            rows.append(row)
            diff = [sum((-1)**(d-t)*comb(d,t)*rows[t][i] for t in range(d+1))
                    for i in range(len(row))]
            for i in range(len(basis),len(row)):
                assert (diff[i]-pow(z-1,d,p)*rows[0][i])%p == 0
            R.add(diff)
    assert len(raw.basis) == len(basis)
    assert len(R.basis) == len(basis)+len(beta)
    print(f"grid g={g} q={q} D={D} v={v} rank={len(raw.basis)} joint={len(R.basis)}")

def geometric():
    for r in [48,64,100,256,512,1024]:
        M,h = 100*r**3,1200*r**2
        delta = F(1,100*r)
        chi = 1+delta-F(h,M)
        # Exact ratio with common integer denominator.
        u,v = chi.numerator, chi.denominator
        s = v**r-u**r
        x,y = v**r,v**r
        g = [0]
        for j in range(1,r+1):
            y = y//v*u
            g.append(M*(x-y)//s)
        assert g[-1] == M and len(g)==r+1
        gaps = [b-a for a,b in zip(g,g[1:])]
        slacks = [h+chi*a-b for a,b in zip(g,g[1:])]
        assert min(gaps)>0 and min(slacks)>=0
        print(f"growth r={r} M={M} min gap={min(gaps)} min slack={float(min(slacks)):.6f}")


def residues():
    count = 0
    for Q in [77,143,221,323,437,899]:
        C = 16
        R = (8*Q)//C
        for t in range(1,Q):
            if gcd(t,Q)>1:
                continue
            assert any(0 < abs(rho) <= R and 1 <= (rho*t)%Q <= C
                       for rho in range(-R,R+1))
            count += 1
    print(f"small-residue matches={count}")


def phases():
    # Selected orbits with distinct means. V only charges the finite fractional
    # parts. Check both the sign on denominators and the positive cost gain.
    E = 10**7
    g = [
        ([E+1],[E]),
        ([E+2,E+3],[E-1]),
        ([E+5],[E+2,E-1]),
        ([E+2,E+3],[E+4,E-2]),
        ([E+10,E-7],[E+2,E+4]),
    ]
    n = 0
    for den,num in g:
        found = False
        for k in range(-2000,2001):
            x = F(k*1000+5,10000*E)
            dc,nc = [[(e*x)%1 for e in elts] for elts in [den,num]]
            if all(0<u<F(1,1000) for u in dc+nc):
                delta = sum(dc)/len(dc)-sum(nc)/len(nc)
                if delta>0:
                    assert sum((-e*x)%1 for e in den)/len(den)+sum(nc)/len(nc)==1-delta
                    n += 1
                    found = True
                    break
        assert found
    assert F(1,100)+24*F(1,999)<F(1,4)
    print(f"phase and sign tests={n} margin={float(F(1,4)-F(1,100)-F(24,999)):.6f}")


def main():
    examples = [
        ([0,1,2],1,F(1,2),4,2),
        ([0,2,3],2,F(1,3),5,3),
        ([0,2,3,4],2,F(1,4),4,2),
        ([0,2,3,5],2,F(2,5),4,3),
        ([0,3,5,7],3,F(1,4),5,3),
        ([0,2,3,4,5],2,F(1,5),3,2),
    ]
    blocks = 0
    for i,(g,h,delta,D,q) in enumerate(examples):
        blocks += quotient(g,h,delta,min(4,D))
        test_grid(g,h,delta,D,q,i)
    geometric()
    residues()
    phases()
    print(f"PASS {blocks} quotient blocks and {len(examples)} joint rank checks")


if __name__ == "__main__":
    main()
