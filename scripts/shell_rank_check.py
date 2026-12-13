#!/usr/bin/env python3
"""Exact finite checks for the shell and block rank lemmas of Paper 23.

The checks sample small parameters in the finite lemmas. They do not
simulate the hypothetical asymptotic sequence of abc triples.
"""
from fractions import Fraction
from math import ceil, comb, prod
from random import Random

from fractional_interpolation_check import Rank, simplex, zbinom


def binom_row(x, z, m, basis):
    return [zbinom(x, a) * comb(m, i) * prod(comb(t, j) for t, j in zip(z, b))
            for a, b, i in basis]


def shell(g, q, D, Dj, h, slope, offset):
    """Integer-grid version with an arbitrary pivot slope v0 divisible by M."""
    r, M = len(g)-1, g[-1]
    b = max([Fraction(1), Fraction(h, M)] +
            [Fraction(g[i]-h, g[i-1]) + Fraction(h, M) for i in range(2, r+1)])
    assert g[1] <= h and 0 < Dj <= D and slope[0] % M == 0
    assert all((u+t) % M == 0 for u,t in zip(slope,g))
    v0, *v = slope
    L, J = D+q-1, Dj+q-1
    U = h*L+M*(r+1)+M
    T = (U+M-1)//M + J-1
    K = ceil(b*L)+r+3
    assert U <= (T+1-J)*M and b*L+r+3 <= K
    basis = [(a, z, i) for a in range((Dj-1)//q+1) for i in range(Dj-q*a)
             for z in simplex(r-1, D-1-q*a-i)]
    mats = [Rank(q), Rank(65519)]
    for m in range(T+1):
        for z in simplex(r-1,K-m):
            c = offset-v0*m+sum((u-v0)*t for u,t in zip(v,z))
            for x in range(-(c//(M*q)), (min(U-1,m*M)-c)//(M*q)+1):
                j = M*q*x+c
                assert 0 <= j < U and j <= m*M and sum(z)+m <= K
                row = binom_row(x,z,m,basis)
                for mat in mats:
                    if len(mat.basis) < len(basis):
                        mat.add(row)
                if all(len(mat.basis) == len(basis) for mat in mats):
                    print(f"shell q={q} g={g} v={slope} offset={offset} "
                          f"D={D} Dj={Dj} T={T} K={K} rank={len(basis)}")
                    return
    raise AssertionError([len(mat.basis) for mat in mats])


def slab(g, q, D, Dj, h, slope, t):
    """Thin-slice rank via a second chain, with affine offsets for every m."""
    r, M = len(g)-1, g[-1]
    b = max([Fraction(1)] + [Fraction(g[i]-h, g[i-1]) for i in range(2,r+1)])
    assert g[1] <= h and slope[0] % M == 0
    assert all((u+s) % M == 0 for u,s in zip(slope,g))
    v0, *v = slope
    L = D+q-1
    U = h*L+M*(r+1)+M
    W = (U+M-1)//M
    base = t+2*W
    K = base+Dj+ceil(b*L)+r+3
    basis = [(0,z,i) for i in range(Dj+1) for z in simplex(r-1,D-1-i)]
    mats = [Rank(q),Rank(65519)]
    for m in range(base,base+Dj+1):
        for z in simplex(r-1,K-m):
            c = v0*(K-m)+sum((u-v0)*s for u,s in zip(v,z))
            for x in range(-((c-M*(m-t-W))//(M*q)), (M*(m-t)-c)//(M*q)+1):
                j = M*q*x+c
                assert M*t <= M*m-j <= M*(t+W)
                row = binom_row(x,z,m,basis)
                for mat in mats:
                    if len(mat.basis) < len(basis):
                        mat.add(row)
                if all(len(mat.basis) == len(basis) for mat in mats):
                    print(f"slice q={q} g={g} v={slope} t={t} "
                          f"D={D} Dj={Dj} W={W} K={K} rank={len(basis)}")
                    return
    raise AssertionError([len(mat.basis) for mat in mats])


def valuation(x, p):
    assert x
    x = Fraction(x)
    n, d = abs(x.numerator), x.denominator
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    while d % p == 0:
        d //= p
        e -= 1
    return e


def rank_det(A):
    B = [[Fraction(x) for x in row] for row in A]
    n = len(B)
    rank, det = 0, Fraction(1)
    for j in range(n):
        k = next((i for i in range(rank,n) if B[i][j]),None)
        if k is None:
            continue
        if k != rank:
            B[rank], B[k] = B[k], B[rank]
            det = -det
        d = B[rank][j]
        det *= d
        for i in range(rank+1,n):
            c = B[i][j]/d
            for k in range(j,n):
                B[i][k] -= c*B[rank][k]
        rank += 1
    return rank, det if rank==n else Fraction(0)


def block_check():
    """Rank deficiency controls the determinant. Force examples with exact equality."""
    rng = Random(26062026)
    count = 0
    for p in (2,3,7,59):
        for W in (1,2,7):
            for m, n in [(2,3),(4,4),(5,3)]:
                for k in range(min(m,n)+1):
                    a, b = [1]*m, [1]*n
                    B = [[0]*n for _ in range(m)]
                    C = [[0]*m for _ in range(n)]
                    for i in range(k):
                        w0 = rng.randint(0,W)
                        a[i], b[i] = p**w0, p**(W-w0)
                        B[i][i] = C[i][i] = 1
                    A = [[x*int(i==j) for j in range(m)] for i,x in enumerate(a)]
                    D = [[x*int(i==j) for j in range(n)] for i,x in enumerate(b)]
                    for X,Y in [(A,B),(C,D)]:
                        for _ in range(10):
                            i,j = rng.sample(range(len(X)),2)
                            c = rng.randint(-7,7)
                            X[i] = [s+c*t for s,t in zip(X[i],X[j])]
                            Y[i] = [s+c*t for s,t in zip(Y[i],Y[j])]
                    mat = [s+t for s,t in zip(A,B)] + [
                        [p**W*x for x in s]+t for s,t in zip(C,D)]
                    r,_ = rank_det(mat)
                    assert m+n-r == k
                    val = valuation(rank_det(A)[1]*rank_det(D)[1],p)
                    assert val == W*k
                    # Undo the normalization with freely chosen common unit factors.
                    dL = [Fraction(1,p**3)]*m
                    dH = [Fraction(1,p**(W+3))]*n
                    raw = [s+t for s,t in zip(A,B)] + [
                        [d*x for d,x in zip(dL,s)]+[d*x for d,x in zip(dH,t)]
                        for s,t in zip(C,D)]
                    assert rank_det(raw)[0] == r
                    count += 1
    print(f"block tests with exact saturation: {count}")


if __name__ == "__main__":
    for case in [
        ([0,1,2],2,8,6,1,[6,-9],13),
        ([0,1,3],3,9,7,2,[-3,5],-25),
        ([0,2,3,4],2,7,5,2,[12,-10,5],7),
        ([0,2,4,6],3,7,6,2,[-24,22,-16],-39),
        ([0,1,3,5],5,7,6,2,[15,9,-18],42),
        ([0,1,2,3,4],2,5,4,1,[8,-5,2,17],-9),
    ]:
        shell(*case)
        g,q,D,Dj,h,v,b = case
        slab(g,q,D,Dj-2,h,v,abs(b)%7)
    block_check()
    print("PASS")
