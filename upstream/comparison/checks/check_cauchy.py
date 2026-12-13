#!/usr/bin/env python3
"""Independent exact tests for cauchy-chapter.tex. Python standard library only."""
from itertools import combinations, product
from math import comb, factorial
from random import Random

P = 10007
rng = Random(20261213)

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

def tr(M):
    return list(map(list, zip(*M)))

def mul(A, B):
    C = tr(B)
    return [[dot(row, col) % P for col in C] for row in A]

def rank(M, p=P):
    pivots = {}
    for raw in M:
        row = [x % p for x in raw]
        for j in range(len(row)):
            a = row[j]
            if not a:
                continue
            if j in pivots:
                q = pivots[j]
                row = [(x-a*y) % p for x,y in zip(row,q)]
            else:
                q = pow(a,-1,p)
                pivots[j] = [(x*q) % p for x in row]
                break
    return len(pivots)

def solve(A, b, p=P):
    rows = [[x % p for x in r] + [v % p] for r,v in zip(A,b)]
    pivots = {}
    for row in rows:
        for j in range(len(row)-1):
            a = row[j]
            if not a:
                continue
            if j in pivots:
                row[:] = [(x - a*y) % p for x,y in zip(row,pivots[j])]
            else:
                v = pow(a,-1,p)
                pivots[j] = [(v*x) % p for x in row]
                break
        else:
            assert row[-1] == 0
    z = [0]*len(A[0])
    for j in sorted(pivots, reverse=True):
        r = pivots[j]
        z[j] = (r[-1] - dot(z,r)) % p
    assert all((dot(z,r)-t)%p == 0 for r,t in zip(A,b))
    return z

def det(M):
    """Integer Bareiss elimination, including pivot swaps."""
    m = [r[:] for r in M]
    sign, old = 1, 1
    for i in range(len(m)-1):
        good = next((j for j in range(i,len(m)) if m[j][i]), None)
        if good is None:
            return 0
        if good != i:
            m[i],m[good] = m[good],m[i]
            sign *= -1
        for j in range(i+1,len(m)):
            for k in range(i+1,len(m)):
                x = m[j][k]*m[i][i] - m[j][i]*m[i][k]
                assert x%old == 0
                m[j][k] = x//old
        old = m[i][i]
    return sign*m[-1][-1]

def kron(vectors):
    x = [1]
    for v in vectors:
        x = [a*b % P for a in x for b in v]
    return x

def toy(u, n):
    # zeta=1/10. tau=3+10007*2^z is used via exact lower bounds and residues.
    L = factorial(2*u)
    Xi, M = 2*u**n, 2*u**(2*n)
    separation = 130*Xi+2
    z = 1 + max(4*n*separation*(2*L).bit_length(), 16*Xi*M.bit_length())
    assert z > 4*n*separation*(2*L).bit_length()
    assert z > 16*Xi*M.bit_length()
    tau_mod = (3+P*pow(2,z,P))%P
    assert tau_mod == 3
    a = [u+x+1 for x in range(u)]
    b = [y+1 for y in range(u)]
    U = [[L // (x-y) for x in a] for y in b]
    assert det(U) and rank(U) == u
    assert all(U[y][x]*(a[x]-b[y])==L for x in range(u) for y in range(u))
    labels,stack = {},[]
    for c in (1,2,3):
        for t in (range(u) if c<3 else [None]):
            leg = [[(1+(t==y))*int(x==(y-c+1)%u) for x in range(u)] for y in range(u)]
            assert det(leg)
            if c<3:
                # Leg permutation differs from the target modulo every prime.
                assert all(leg[y][(y-2)%u]==0 for y in range(u))
            out = [b[(y-c+1)%u] for y in range(u)]
            assert all(not leg[y][x] or out[y]==b[x] for y in range(u) for x in range(u))
            R = [[dot(row,col) for col in tr(U)] for row in leg]
            assert max(map(max,R)) <= 2*L
            assert det(R) and rank(R)==u
            full = [[R[y][x]*(a[x]-out[y]) for x in range(u)] for y in range(u)]
            assert all(all(v==(1+(t==y))*L for v in row) for y,row in enumerate(full))
            assert rank(full) == 1
            stack += full
            labels[c,t]=R
    assert rank(stack) == 1
    # Rational rank is full once the integral matrix is full rank modulo P.
    # Per-word lift blocks are checked directly, with no free coordinates suppressed.
    for xword in product(range(u),repeat=n):
        columns=[]
        for c in (1,2):
            for tword in product(range(u),repeat=n):
                col = [[R for R in tr(labels[c,t])[x]] for t,x in zip(tword,xword)]
                columns.append(kron(col+[[1,-c]]))
        assert rank(columns)==2*u**n
    print(f"toy u={u} n={n}: common rank 1, lifted cheap rank {M}/{M}, heights via z={z}")

def decode(u,n,k,all_words=True):
    """Check all ordinary and unrestricted slots on bases for the good spaces."""
    masks = list(product(range(u),repeat=n)) if all_words else [
        tuple(rng.randrange(u) for _ in range(n)) for i in range(5)]
    for y in masks:
        rows,bes,colors=[],[],[]
        for c in (1,2,3):
            for j in range(k+1):
                for wrong in combinations(range(n), j):
                    f = [[0,1] if a in wrong else [1,(y[a]-c+1)%u+1] for a in range(n)]
                    v = kron(f)
                    rows.append(v)
                    bes.append(v[0]*pow(c,-1,P)%P)
                    colors.append(c)
        if n==1:
            eq = [kron([v,[1,-c]]) for v,c in zip(rows,colors)]
            for w in rows:
                z=solve(eq+[kron([w,[1,0]])],[0,0,0,1])
                assert all(dot(z,a)%P==0 for a in eq)
        else:
            assert rank(rows)==3*sum(comb(n,j) for j in range(k+1))
            z=solve(rows,bes)
            assert all((v[0]-c*dot(z,v))%P==0 for v,c in zip(rows,colors))
    print(f"decoder u={u} n={n} k={k}: {len(masks)} output words, all targets")

def kernels(u,n,k):
    # Quotient exactly k+1 output factors by their ordinary packet subspaces.
    # A bad factor contributes the row (1,...,1), by the exact displacement.
    # In unrestricted factors the first-coordinate map R is invertible.
    words = list(product(range(u),repeat=n))
    rows=[]
    for bad in combinations(range(n),k+1):
        good = [i for i in range(n) if i not in bad]
        for vals in product(range(u),repeat=len(good)):
            rows.append([int(tuple(x[i] for i in good)==vals) for x in words])
    predicted=sum(comb(n,h)*(u-1)**(n-h) for h in range(k+1,n+1))
    assert rank(rows)==predicted
    assert all(any(v) for v in tr(rows))
    print(f"kernel u={u} n={n} k={k}: relative codimension {predicted}/{u**n}, no coordinate line")

def hermite_separation():
    for p,d,N in [(3,6,3),(5,8,4),(7,17,5),(10007,4,8)]:
        degree=N*(d+1)
        H = [[comb(j,h)*pow(x,j-h,p)%p if j>=h else 0 for j in range(degree)]
             for x in range(N) for h in range(d+1)]
        assert rank(H,p)==degree
        target=[int(i==0) for i in range(degree)]
        selector=solve(H,target,p)
        assert [dot(selector,row)%p for row in H]==target
        print(f"central Hermite selector p={p} d={d} centres={N}: rank {degree}")

def exact_minor():
    # gcd(C,P_aux)=6, W may lose rank modulo an auxiliary prime.
    count = 0
    for w,k,e in [(1,3,0),(2,3,1),(2,4,2),(4,5,3)]:
        D=w+2*k
        for _ in range(30):
            W=[[int(i==j)*(2+j) for j in range(w)] for i in range(D)]
            Z = [[rng.randrange(-5,6) if i<w+e else 0 for j in range(k)] for i in range(D)]
            K = [[Z[i][j]+30*rng.randrange(-4,5) for j in range(k)] for i in range(D)]
            assert rank([x+y for x,y in zip(W,Z)])<=w+e
            A=[[rng.randrange(-7,8) for j in range(k)] for i in range(D)]
            def J(mult):
                return [[mult*x+6*y for x,y in zip(u,v)] for u,v in zip(K,A)]
            J0,J1=J(4),J(3)
            assert all((a-b)==c and a%2==0 and b%3==0
                       for x,y,z in zip(J0,J1,K) for a,b,c in zip(x,y,z))
            values=[det([x+y+z for x,y,z in zip(W,K,j)]) for j in [J0,J1]]
            assert values[0]==values[1] and values[0]%(6**k * 30**(k-e))==0
            count += int(values[0]!=0)
    assert count>100
    print(f"integer minor: {count} nonzero, residual rank cost exact inequality with gcd(C,P)=6")

def projections():
    # Directly attain equality in the two-sided projection bound.
    for D,copies in [(3,1),(5,2),(8,3)]:
        L=factorial(2*D)
        a,b=[D+i for i in range(D)],[i for i in range(D)]
        Q=[[L//(x-y) for x in a] for y in b]
        R=[[Q[i%D][j%D]*int(i//D==j//D) for j in range(D*copies)]
           for i in range(D*copies)]
        def displacement(S):
            return [[v*(a[j%D]-b[i%D]) for j,v in enumerate(row)] for i,row in enumerate(S)]
        assert rank(displacement(R))==copies
        blocks=[]
        for y in range(D):
            block=[[v*int(i%D==j%D==y) for j,v in enumerate(row)] for i,row in enumerate(R)]
            assert rank(displacement(block))==copies
            blocks.append(block)
        W=[[sum(block[i][j] for block in blocks) for j in range(D*copies)] for i in range(D*copies)]
        assert rank(W)==rank(displacement(W))==D*copies
        print(f"two-sided projection D={D} copies={copies}: equality with T={D}")

def robust_distance():
    # Test the abstract tensor-support step by exhaustive enumeration.
    # Code in each factor is the ternary repetition code, distance 3.
    for n,k in [(2,0),(2,1),(3,1),(4,1)]:
        words = list(product(range(3),repeat=n))
        basis=[]
        for j in range(k+1):
            for bad in combinations(range(n), j):
                for values in product(range(2),repeat=j):
                    support=[a for a,x in enumerate(words) if all(x[b]==v for b,v in zip(bad,values))]
                    basis.append(support)
        best=len(words)+1
        for coefs in product(range(3), repeat=len(basis)):
            if not any(coefs):
                continue
            current=[0]*len(words)
            for c,positions in zip(coefs,basis):
                for a in positions:
                    current[a]+=c
            best=min(best,sum((c%3)!=0 for c in current))
        assert best==3**(n-k)
        print(f"support code n={n} k={k}: minimum {best} among {3**len(basis)-1} words")


if __name__=="__main__":
    assert __debug__ and all(P%j for j in range(2,101))
    for u in (3,4,5,7,9):
        toy(u,1)
        decode(u,1,0)
    toy(3,2)
    for n,k in [(2,0),(3,0),(5,1)]:
        decode(3,n,k)
        kernels(3,n,k)
    decode(3,8,2,False)
    hermite_separation()
    exact_minor()
    projections()
    robust_distance()
    print("ALL CHECKS PASSED")
