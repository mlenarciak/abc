#!/usr/bin/env python3
"""Exact finite checks for sign-rigidity.tex, standard library only."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import gcd
from random import Random


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def dot(x,y):
    return sum(u*v for u,v in zip(x,y))


def mm(*factors):
    a = factors[0]
    for b in factors[1:]:
        assert len(a[0])==len(b)
        bt = transpose(b)
        a = [[dot(row,col) for col in bt] for row in a]
    return a


def sc(k,a):
    return [[k*x for x in row] for row in a]


def add(*terms):
    return [[sum(entries) for entries in zip(*rows)] for rows in zip(*terms)]


def sub(a,b):
    return add(a,sc(-1,b))


def block(a,b,c,d):
    return [x+y for x,y in zip(a,b)]+[x+y for x,y in zip(c,d)]


def cols(a,idx):
    return [[row[j] for j in idx] for row in a]


def fro2(a):
    return sum(x*x for row in a for x in row)


def reduce(a):
    n,m = len(a),len(a[0])
    aug = [list(map(Q,v+w)) for v,w in zip(a,eye(n))]
    r,det = 0,Q(1)
    for j in range(m):
        p = next((i for i in range(r,n) if aug[i][j]),None)
        if p is None:
            continue
        if p!=r:
            aug[p],aug[r] = aug[r],aug[p]
            det *= -1
        z = aug[r][j]
        det *= z
        aug[r] = [x/z for x in aug[r]]
        for i in range(n):
            if i!=r:
                aug[i] = [x-aug[i][j]*y for x,y in zip(aug[i],aug[r])]
        r += 1
    return r,det if n==m==r else 0,[row[m:] for row in aug]


def inverse(a):
    r,_,v = reduce(a)
    assert r==len(a) and mm(a,v)==eye(r)
    return v


def rank(a):
    return reduce(a)[0]


def det(a):
    return reduce(a)[1]


def packed(a):
    assert all(x in (-1,1) for row in a for x in row)
    return [sum((x<0)<<i for i,x in enumerate(row)) for row in a]


def check_pair(A,B,d):
    """Exact Gram, cross and parity identities by packed sign products."""
    n = len(A)
    g = gcd(n,d)
    a,b,c = d//g,n//g,(n-d)//g
    gd = cross = 0
    x,y = packed(A),packed(B)
    for i,(u,v) in enumerate(zip(x,y)):
        for j,(r,s) in enumerate(zip(x,y)):
            gram = (a*(n-2*(u^r).bit_count())+c*(n-2*(v^s).bit_count())
                    -b*n*(i==j))
            gd += gram*gram
            cross += (n-2*(u^s).bit_count())**2
    total = 2*gd+4*a*c*cross
    if n%2:
        assert total>=4*a*c*n*n
    if n%4==2 and b%2:
        assert total>=2*n*n
    if total==0:
        assert n%(a*b*c)==0
    return total


def exact(A,B,d):
    assert check_pair(A,B,d)==0
    assert check_pair(transpose(A),transpose(B),d)==0


def parity():
    cnt = 0
    # Common row and column sign changes normalize the first row and column of A.
    for n in (2,3):
        for x in product([-1,1],repeat=(n-1)**2):
            u = iter(x)
            A = [[next(u) if i*j else 1 for j in range(n)] for i in range(n)]
            for y in product([-1,1],repeat=n*n):
                B = [list(y[i:i+n]) for i in range(0,n*n,n)]
                for d in range(1,n):
                    check_pair(A,B,d)
                    cnt += 1
    rng = Random(1977)
    for n in range(4,33):
        for d in range(1,n):
            def signs():
                return [[(-1)**rng.randrange(2) for _ in range(n)] for _ in range(n)]
            check_pair(signs(),signs(),d)
            cnt += 1
    print(f"PASS  {cnt} parity inequalities, exhaustive after normalization at N=2,3")


def walsh(n):
    assert n>0 and n&(n-1)==0
    return [[(-1)**((i&j).bit_count() & 1) for j in range(n)] for i in range(n)]


def small(d):
    H = walsh(d)
    return block(H,H,H,H),block(H,sc(-1,H),sc(-1,H),H)


def large():
    """Order 320, rank 64 and 256. Assemble the two sign matrices explicitly."""
    p = 19
    squares = {i*i%p for i in range(1,p)}
    H = [[1]*20]+[[1]+[1 if (x-y)%p in squares else -1 for y in range(p)]
                  for x in range(p)]
    assert mm(H,transpose(H))==sc(20,eye(20))
    D = 16
    G = walsh(4)
    alpha = [0,2,3,1]
    shifts = [[alpha[x],x,x,x] for x in range(4)]
    trans = [[None]*D for _ in range(D)]
    end = [[None]*D for _ in range(D)]
    for x in range(4):
        for g in range(4):
            for y in range(4):
                src = 4*g+y
                for j in range(4):
                    dst = 4*(g^shifts[x][j])+(y+j)%4
                    assert trans[src][dst] is None
                    trans[src][dst] = 5*x+j+1, 5*x+j, 1
                for yy in range(4):
                    dst = 4*(g^alpha[x]^x)+yy
                    assert end[dst][src] is None
                    end[dst][src] = 5*x, 5*x+4, G[yy][(y+6)%4]
    def assemble(labels):
        def entry(i,j):
            x,y,t = labels[i%D][j%D]
            return H[i//D][x]*H[j//D][y]*t
        return [[entry(i,j) for j in range(320)] for i in range(320)]
    A,B = assemble(end),assemble(trans)
    exact(A,B,64)
    print("PASS  both exact sign identities at N=320, d=64")


def sparsity():
    """Check the two errors and support counts after flipping a sign."""
    for d in [1,2,4,8,16]:
        N = 2*d
        A,B = small(d)
        exact(A,B,d)
        A[0][0] *= -1
        for sign in [1,-1]:
            F = block(A,B,B,sc(sign,A))
            E = sub(mm(F,transpose(F)),sc(2*N,eye(2*N)))
            Et = sub(mm(transpose(F),F),sc(2*N,eye(2*N)))
            assert mm(E,F)==mm(F,Et)
            def stats(E):
                return sum(any(v) for v in E),sum(x!=0 for row in E for x in row)
            r,t = stats(E)
            u,v = stats(Et)
            assert r*u>0 and 4*u*t>=N*r and 4*r*v>=N*u
    print("PASS  two-sided support inequalities for one-sign changes")

def compression():
    """Exact compression expansion with partial isometry and rank losses."""
    n,h = 6,4
    d = n-h
    I = eye(n)
    Z = eye(n)
    for i in range(d):
        Z[i][i] = 0
    assert mm(Z,transpose(Z),Z)==Z
    B = sc(3,Z)
    ν = n**8
    # Rational non-coordinate projection (two columns of a Householder reflection).
    H = sub(I,[[Q(2,n)]*n for _ in range(n)])
    assert mm(H,H)==I
    P = mm(H,sub(I,Z),H)
    J = sub(I,P)
    γ = Q(1,7*ν)
    weights = add(J,sc(γ,P))
    for loss in (0,1,2):
        Xi = eye(n)
        for i in range(loss):
            j = d+i
            Xi[i][i],Xi[i][j],Xi[j][i],Xi[j][j] = 0,-1,1,ν//3
        assert det(Xi)==1
        X = inverse(Xi)
        T = sc(Q(ν,3),mm(X,weights))
        Ti = inverse(T)
        E = mm(sub(Z,T),J)
        G = sub(mm(B,Xi,B),sc(ν,B))
        left = sc(Q(1,3*ν),G)
        assert left==sub(mm(Z,weights,Ti,Z),Z)
        right = add(mm(E,Ti,Z),sc(-1,mm(T,P,Ti,E)),
                    sc(-1,mm(T,P,Ti,Z,transpose(Z),Z,P)),sc(γ,mm(Z,P,P,Ti,Z)))
        assert left==right
        v = rank(G)
        assert v==h-loss and rank(sub(B,sc(ν,X)))<=v+d and 16*(v+d)>15*h
        assert G==mm(B,sub(Xi,sc(h*n**6,transpose(B))),B)
    print("PASS  exact inverse identities at compression ranks 4,3,2")


def border():
    """Rational bases and exact nonzero bordered determinants for deficient K."""
    d = h = 4
    n = 8
    A,B = small(d)
    zero = sc(0,eye(2))
    H = block(walsh(2),zero,zero,walsh(2))
    R = sc(Q(1,2),H+sc(-1,H))
    F = sc(Q(1,4),mm(B,R))
    assert mm(transpose(R),R)==mm(transpose(F),F)==eye(4)
    assert sc(4,mm(F,transpose(R)))==B
    C1,C2 = cols(A,range(d)),cols(transpose(A),range(d))
    vol1,vol2 = det(mm(transpose(C1),C1)),det(mm(transpose(C2),C2))
    assert vol1>0 and vol2>0
    for v in range(1,5):
        M = [[(i+1)*int(i==j and i<v) for j in range(n)] for i in range(n)]
        K = mm(transpose(R),M,F)
        assert rank(K)==v
        def extend(U,K):
            for idx in combinations(range(n),h-v):
                L = cols(eye(n),idx)
                if rank([a+b for a,b in zip(K,mm(transpose(U),L))])==h:
                    return L
            raise AssertionError
        if v<h:
            E1,E2 = extend(R,K),extend(F,transpose(K))
            Mtilde = add(M,mm(E1,transpose(E2)))
        else:
            Mtilde = M
        z = sc(0,eye(d))
        gap = det(block(Mtilde,C2,transpose(C1),z))
        proj = det(mm(transpose(R),Mtilde,F))
        assert gap and gap.denominator==1 and gap**2==proj**2*vol1*vol2
        # The product of nonzero singular values squared equals the sum of
        # squared minors of maximal order, by Cauchy--Binet.
        prod2 = sum(det(cols([K[i] for i in rows],cc))**2
                    for rows in combinations(range(h),v) for cc in combinations(range(h),v))
        assert prod2>=proj**2>=Q(1,n**(2*d))
    print("PASS  integral bordered determinants at ranks 1,2,3,4")


def main():
    parity()
    large()
    sparsity()
    compression()
    border()


if __name__=="__main__":
    main()
