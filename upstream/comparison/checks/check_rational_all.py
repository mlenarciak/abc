#!/usr/bin/env python3
"""Exact finite checks for rational-all.tex, standard library only.

Check actual scales, signs, permutations and selected full columns
without materializing matrices of order N. A separate small chain
exercises all shears and the rectangular last layer at once.
"""
from functools import lru_cache
from fractions import Fraction as Q
from math import isqrt, gcd
from itertools import product


def transpose(a):
    return [list(row) for row in zip(*a)]


def mm(a, b):
    assert len(a[0]) == len(b)
    columns = transpose(b)
    return [[sum(x*y for x,y in zip(row,col)) for col in columns] for row in a]


def minus(a,b):
    return [[x-y for x,y in zip(row,col)] for row,col in zip(a,b)]


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def sc(v, a):
    return [[v*x for x in row] for row in a]


def inverse(a):
    n = len(a)
    aux = [list(map(Q, r+s)) for r,s in zip(a,eye(n))]
    for j in range(n):
        pos = next(i for i in range(j,n) if aux[i][j])
        aux[j],aux[pos] = aux[pos],aux[j]
        aux[j] = [x/aux[j][j] for x in aux[j]]
        for i in range(n):
            if i!=j and aux[i][j]:
                aux[i] = [x-aux[i][j]*y for x,y in zip(aux[i],aux[j])]
    ans = [row[n:] for row in aux]
    assert mm(a,ans)==eye(n)
    return ans


def signature(row):
    return sum((x < 0) << i for i, x in enumerate(row))


@lru_cache(None)
def hadamard(n):
    p = n-1
    if n & (n-1) == 0:
        a = [[(-1)**((i&j).bit_count() & 1) for i in range(n)] for j in range(n)]
    elif p%4==3 and all(p%t for t in range(2, isqrt(p)+1)):
        sq = {x*x % p for x in range(1, p)}
        a = [[1]*n]+[[1]+[1 if (x-y) % p in sq else -1 for y in range(p)]
                      for x in range(p)]
    else:
        assert n>1 and n%2==0, n
        b = hadamard(n//2)
        a = [r+r for r in b] + [r+[-x for x in r] for r in b]
    assert all(len(s)==n and set(s)<= {-1,1} for s in a)
    v = [signature(s) for s in a]
    assert all(2*(x^y).bit_count()==n for i,x in enumerate(v) for y in v[:i])
    return a


def floor_root(x,n):
    """Floor of the n-th root of a nonnegative rational."""
    y = x.numerator//x.denominator
    if y<=1:
        return y
    lo = 1<<((y.bit_length()+n-1)//n)
    while True:
        t = ((n-1)*lo+y//lo**(n-1))//n
        if t>=lo:
            break
        lo = t
    assert lo**n<=x<(lo+1)**n
    return lo


def round_root(x,n,step=1):
    """Nearest multiple of step to x^(1/n), ties upwards."""
    t = step*floor_root(x/ Q(step**n),n)
    return t + step*(Q(2*t+step,2)**n<=x)


def lengths(a,c):
    q,r = divmod(c,a)
    n = [(2*i*r+a)//(2*a) for i in range(a+1)]
    p = [i*r-a*n[i] for i in range(a+1)]  # a times the prefix discrepancy
    L = [q+n[i]-n[i-1] for i in range(1,a+1)]
    assert sum(L)==c and len([t for t in L if t==q+1])==r
    assert p[0]==p[-1]==0 and max(2*abs(j) for j in p)<=a
    assert all(p[i+1]-p[i]==c-a*L[i] for i in range(a))
    return q,r,p,L


def rebalance(t,S):
    sp = t*((2*S+t)//(2*t))
    L = [[1,t],[0,1]]
    B = sc(Q(sp,S),[[1,0],[-Q(1,t),1]])
    assert all((u*S).denominator==1 for row in B for u in row)
    raw = mm(mm(L,B),L)
    assert raw==sc(Q(sp,S),[[0,t],[-Q(1,t),0]])
    return raw,L,B


def scales(a,b,m,h):
    """All roundings in the manuscript and all actual path scaling factors."""
    c = b-a
    q,r,p,l = lengths(a,c)
    M = m*b
    D = m*a*c*h*h
    d = m*a*D
    N = M*D
    sig2,lam2 = a*h*h,c*h*h
    assert N*a==d*b and M*M*sig2*c==M*M*lam2*a==N*b
    S0 = m*c*M**6*D**7
    assert N**16==(M*M*sig2*S0)**2
    S = S0 + floor_root(Q(S0**2,D**5),2)
    if (S-S0)**2*D**5<S0**2:
        S+=1
    assert (S-S0-1)**2*D**5<S0**2<=(S-S0)**2*D**5
    Z2 = M*M*sig2*S*S
    T = round_root(D**3,1,M*sig2)
    eps = Q(1,floor_root(D**41,16))
    assert T%(M*sig2)==0 and Q(1,T)+Q(T*a*D,2*S)<=Q(4,D**3)
    vals = [Q(1)]*a
    for parity in [1,0]:
        for i in range(1,a):
            if i%2!=parity:
                continue
            ops = []
            for sign in [1,-1]:
                t = round_root(S**(4*a)*Q(Z2)**(sign*p[i]),8*a,M)
                assert t%M==0 and Q(1,t)<=eps and Q(t,2*S)<=eps
                assert t<=2*M**6*floor_root(D**71,16)
                raw,_,B = rebalance(t,S)
                assert abs(B[0][0]-1)<=eps and abs(B[1][0])<=2*eps
                ops.append(raw)
            ab = mm(*ops)
            ab = mm(ab,ab)
            assert ab[0][1]==ab[1][0]==0
            vals[i-1] *= ab[0][0]
            vals[i] *= ab[1][1]
    # Compare |xi_i|/Z^(c/a-q_i) by taking the 2a-th power.
    for i,xi in enumerate(vals):
        error = xi**(2*a)/Q(Z2)**(c-a*l[i])
        assert (1-32*eps)**(2*a) <= error <= (1+32*eps)**(2*a)
    # Exact cancellation of entropy, clearing logarithms and square roots.
    z02 = M*M*sig2*S0**2
    assert Q(z02**c,(M*M*lam2)**a)==Q(N**(15*b-16*a)*a**a*c**c,b**b)
    assert 15*b>336*a
    return N,d

def partitions(a,b,m,h):
    """Cover both supports and test signed columns with square roots cleared."""
    assert m in (4,8,16)  # x^s+x+1 irreducible for these selected orders
    c = b-a
    q,r,p,L = lengths(a,c)
    w = h*h
    hadamard(m*b)
    f = hadamard(a*w)
    ft = transpose(f)
    # Odd end step. The conjugated outer shear may include f*f/(a*w).
    T = round_root((m*a*c*w)**3,1,m*b*a*w)
    for x,y in product([f,ft],repeat=2):
        rot = sc(Q(T,a*w),mm(transpose(x),y))
        assert all(t%(m*b)==0 for row in rot for t in row)
    G = hadamard(c*w)
    gt = transpose(G)
    def alpha(i):
        return (i << 1) ^ ((m+3) if 2*i >= m else 0)
    def s(i,j,x):
        return alpha(x) if L[i]%2==0 and j==1 else x
    def mu(i,j):
        return sum(L[:i])+j-1
    mask = set()
    ends = [set(),set()]
    ncol = 0
    for i,x in product(range(a),range(m)):
        shift,carry = 0,0
        for j in range(1,L[i]+1):
            t,v = s(i,j,x),mu(i,j)
            shift ^= t
            carry += v
            assert (t,v) not in mask
            mask.add((t,v))
        for half in [0,1]:
            zshift = (-1)**half*(i+1)%a
            assert (shift,zshift) not in ends[half]
            ends[half].add((shift,zshift))
        # Use the actual signs for sample inputs from both outer halves.
        for g,z0 in [(0,0),(m//2, a*w-1)]:
            y0 = (i+x+g)%c
            y,gout = y0,g
            vec = [int(r==z0) for r in range(a*w)]
            for j in range(L[i],0,-1):
                trans = (gout ^ shift)>=m//2 if j==L[i] and L[i]%2 else j%2==0
                A = ft if trans else f
                vec = [sum(t*u for t,u in zip(row,vec)) for row in A]
                gout ^= s(i,j,x)
                y = (y+mu(i,j))%c
            assert gout==g^shift and y==(y0+carry)%c
            half = gout>=m//2
            # R_in gives -F^t on the first input half and F on the second.
            if L[i]%2:
                A = f if half else ft
                vec = [sum(t*u for t,u in zip(row,vec)) for row in A]
            vec = [v if half else -v for v in vec]
            scale = (-1 if not half else 1)*(a*w)**((L[i]+1)//2)
            assert vec==[scale*int(j==z0) for j in range(a*w)]
            gout ^= m//2
            # R_out gives G upon returning to the first half, -G^t otherwise.
            out = gt if gout<m//2 else G
            sign = -1 if gout<m//2 else 1
            zout = (z0//w+sign*(i+1))%a
            col = [sign*row[y*w+z0%w] for row in out]
            gout ^= m//2
            assert gout==g^shift and all(abs(v)==1 for v in col)
            assert (zout-z0//w)%a==(-1)**half*(i+1)%a
            ncol += 1
    assert mask==set(product(range(m),range(c)))
    assert ends[0]==ends[1]==set(product(range(m),range(a)))
    return ncol


def block(A,B,C,D):
    return [r+s for r,s in zip(A,B)] + [r+s for r,s in zip(C,D)]


def shear(U):
    """Return pairs of exact matrices for the factorization of R(U)."""
    zero = sc(0,U)
    I = eye(len(U))
    I2 = eye(2*len(U))
    N = block(zero,I,zero,zero)
    J = block(zero,zero,zero,U)
    pairs = [(N,J),(transpose(N),block(sc(-1,transpose(U)),zero,zero,zero)),(N,J)]
    total = I2
    for n,k in pairs:
        assert mm(n,n)==mm(k,n)==sc(0,I2)
        total = mm(total,minus(I2,sc(-1,mm(n,k))))
    assert total==block(zero,U,sc(-1,transpose(U)),zero)
    return pairs


def check_chain():
    """A surrogate chain with three unequal paths and all shared shears."""
    q,M,S,T = 21,4,10**6+3,20
    Z = M*S
    I = eye(6)
    def perm(t):
        return [[int(j==t[i]) for j in range(len(t))] for i in range(len(t))]
    W = [I]+[perm([0,1,3,2,4,5]) if j%2 else perm([1,0,2,3,5,4])
              for j in range(1,q+1)]
    P = [I]
    for j in range(1,q+1):
        P.append(mm(P[-1],W[j]))
    L = [I for _ in range(q+1)]
    D = [I for _ in range(q+1)]
    # Translate half-ordered coordinates to the path-ordered basis.
    change = perm([0,2,4,1,3,5])
    def translate(p,a):
        return mm(mm(transpose(p),a),p)
    pairs = shear([[1,0,0],[0,-1,0],[0,0,1]])+shear(eye(3))
    for j,(n,k) in zip([1,3,5,17,19,21],pairs):
        n = translate(change,n)
        k = translate(change,k)
        L[j-1] = minus(I,sc(-T,n))
        L[j] = inverse(L[j-1])
        B = translate(P[j-1],k)
        rounded = [[Q(round(Q(S*x,T)),S) for x in row] for row in B]
        E = translate(transpose(P[j-1]),rounded)
        assert mm(E,n)==sc(0,I)
        D[j] = minus(I,sc(-1,E))
        exact = mm(mm(L[j-1],D[j]),L[j])
        assert exact==minus(D[j],sc(-T,mm(n,E)))
    def lift(A,e):
        U = eye(3)
        for i,j in product(range(2),repeat=2):
            U[i+e][j+e] = A[i][j]
        return [[U[i//2][j//2]*int(i%2==j%2) for j in range(6)] for i in range(6)]
    for edge,j0 in [(0,7),(1,12)]:
        for j,t in enumerate([64,1024,64,1024],j0):
            raw,U,R = rebalance(t,S)
            D[j] = lift(R,edge)
            L[j-1] = mm(L[j-1],lift(U,edge))
            L[j] = lift(U,edge)
    center = L[6]
    for j in range(7,16):
        center = mm(mm(center,D[j]),L[j])
    assert all(not x for i,row in enumerate(center) for j,x in enumerate(row) if i!=j)
    Gam = [translate(P[j],L[j]) for j in range(q+1)]
    C = [inverse(g) for g in Gam]
    A = [I]+[sc(Z,mm(translate(P[j-1],D[j]),W[j])) for j in range(1,q+1)]
    for g in Gam+C:
        assert all(t%M==0 for row in minus(g,I) for t in row)
    for f in A[1:]:
        assert all(t%M==0 for row in f for t in row)
    Ai = [inverse(t) for t in A]
    B = [[Z*int(i==j) for j in [0,1,4,5]] for i in range(6)]
    Bp = sc(Q(1,Z*Z),transpose(B))
    assert mm(Bp,B)==eye(4)
    R = [I]
    Ri = [I]
    for j in range(1,q+1):
        R.append(mm(mm(R[-1],A[j]),Gam[j]))
        Ri.append(mm(mm(C[j],Ai[j]),Ri[-1]))
    rows = [mm(Gam[i],Ri[i]) for i in range(q+1)]+[mm(Bp,Ri[q])]
    cols = R+[mm(R[-1],B)]
    def Y(i,j):
        return mm(rows[i],cols[j])
    for i in range(q+1):
        # Forward entries from every starting layer, including the last step.
        X = Gam[i]
        moving = L[i]
        for j in range(i,q+1):
            if j>i:
                X = mm(mm(X,A[j]),Gam[j])
                moving = mm(mm(moving,D[j]),L[j])
            assert Y(i,j)==X
            assert X==sc(Z**(j-i),mm(mm(transpose(P[i]),moving),P[j]))
        assert Y(i,q+1)==mm(X,B)
    assert Y(q+1,q+1)==eye(4)
    for i in range(1,q+2):
        lower = Ai[i] if i<=q else Bp
        for j in range(i-1,-1,-1):
            if j<i-1:
                lower = mm(mm(lower,C[j+1]),Ai[j+1])
            assert lower==Y(i,j)
    # Additional non-permutation rational orthogonal transformations.
    for s in (2,4):
        shear(sc(Q(1,s),hadamard(s*s)))


def main():
    check_chain()
    print("PASS  rational rectangular completion, shifts and integral shears")
    examples = [(1,23,16,2), (2,47,16,2), (3,71,4,2), (5,116,4,2),
                (5,117,4,2), (6,137,4,2)]
    for a,b,m,h in examples:
        assert gcd(a,b)==1 and 5*b>112*a
        N,d = scales(a,b,m,h)
        ncol = partitions(a,b,m,h)
        print(f"PASS  k={b}/{a}  N={N}  d={d}  {ncol} unrounded signed columns")
    count = 0
    for a in range(1,13):
        for b in range(112*a//5+1, 25*a+1):
            # Larger sizes for the scalar checks. No Hadamards needed.
            scales(a,b,4,128)
            count += 1
    print(f"PASS  {count} additional scalar and fractional power checks")


if __name__=="__main__":
    main()
