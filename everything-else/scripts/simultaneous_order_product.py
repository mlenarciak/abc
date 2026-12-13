#!/usr/bin/env python3
"""Exact finite checks for simultaneous-order-product.tex.

Use miniature parameters and verify dimensions at each actual cutoff.
The large constants in the theorem are for its asymptotic argument.
No third-party packages are needed.
"""
from itertools import product
from math import comb, factorial, prod

P = 1000000007

def pivots(cols, n):
    piv, good = {}, []
    for c, t in enumerate(cols):
        v = tuple(x % P for x in t)
        for i, x in enumerate(v):
            x = v[i]
            if not x:
                continue
            if i in piv:
                v = tuple((a - x*b) % P for a,b in zip(v,piv[i]))
            else:
                inv = pow(x,-1,P)
                piv[i] = tuple(a*inv % P for a in v)
                good.append(c)
                break
        if len(piv)==n:
            return good
    return good

def det(M):
    p, s = 1, 1
    for i in range(len(M)-1):
        if not M[i][i]:
            j = next(j for j in range(i+1,len(M)) if M[j][i])
            M[i], M[j] = M[j], M[i]
            s *= -1
        a=M[i][i]
        for j in range(i+1,len(M)):
            for h in range(i+1,len(M)):
                u = M[j][h]*a-M[j][i]*M[i][h]
                assert u%p==0
                M[j][h]=u//p
        p=a
    return s*M[-1][-1]


def valuation(n,p):
    assert n != 0 and p >= 2
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v


def prime_powers(Q):
    n=Q
    for p in range(2,Q+1):
        if n%p==0:
            e=valuation(n,p)
            n//=p**e
            yield p,e
        if n==1:
            break


def good_primes():
    n=0
    for Q in range(2,100):
        for d in range(1,151):
            good=1
            for p,e in prime_powers(Q):
                h=valuation(d,p)
                # Equivalent to h <= 2e log(d)/log(Q).
                if Q**h <= d**(2*e):
                    good *= p**e
                for a in range(1,6):
                    for y in range(1,6):
                        if y%p==0:
                            continue
                        x=y+p**max(a,2 if p==2 else 1)
                        assert valuation(x**d-y**d,p)==valuation(x-y,p)+h
                        n+=1
            assert good**2>=Q
    return n

def power_quotient(numerator, denominator, p, modulus):
    # The p-adic quotient is integral in each call.
    power=p**valuation(denominator,p)
    assert numerator%power==0
    return (numerator//power)*pow(denominator//power,-1,modulus)%modulus


def logarithm(x,p,precision):
    assert (x-1)%(4 if p==2 else p)==0
    # r - v_p(r) >= r/2, so the omitted terms vanish.
    modulus=p**precision
    return sum(power_quotient((-1)**(r+1)*(x-1)**r,r,p,modulus)
               for r in range(1,2*precision+2))%modulus


def index(weights,D):
    return [t for t in product(*(range((D+w-1)//w) for w in weights))
            if sum(a*b for a,b in zip(weights,t))<D]


def choose(c,mu):
    return prod(comb(x,a) for x,a in zip(c,mu))


def generators(weights,Q,m):
    depth=[1 if a==1 else m*a for a in weights]
    factor=2 if Q%4==2 else 1
    return tuple(1+(2*i+1)*factor*Q**v for i,v in enumerate(depth))


def local_expansions():
    count=0
    for m in (2,4,8):
        for Q in (2,6,9,20):
            weights=(1,1,2,3)
            Z=generators(weights,Q,m)
            for p,e in prime_powers(Q):
                for R in (3,10,17):
                    N=(e*R+3)//4
                    M=p**N
                    prec=N+R+2
                    logs=[logarithm(z,p,prec) for z in Z]
                    terms=index((1,2*m,3*m),R)
                    for c in ((1,2,1,3),(5,0,3,7),(0,1,0,2),(4,5,6,7)):
                        low=sum(x*y for x,y in zip(c[:2],logs[:2]))
                        high=[x*y for x,y in zip(c[2:],logs[2:])]
                        Zc=prod(pow(z,x,M) for z,x in zip(Z,c))%M
                        for t in range(m):
                            values=[t*low,t*high[0],t*high[1]]
                            total=0
                            for ijs in terms:
                                den=prod(factorial(r) for r in ijs)
                                num=prod(x**r for x,r in zip(values,ijs))
                                total+=power_quotient(num,den,p,M)
                            assert total%M==pow(Zc,t,M)
                            count+=1
    return count


def grid_test(weights,D,Q,m):
    Z=generators(weights,Q,m)
    k=len(weights)
    indices=index(weights,D)
    n=m*len(indices)
    points=sorted(product(*(range(m*((D+w-1)//w)) for w in weights)),
                  key=lambda p:(sum(p),p))
    def col(c):
        value=prod(z**x for z,x in zip(Z,c))
        return [choose(c,mu)*value**t for t in range(m) for mu in indices]
    pv=pivots((col(c) for c in points),n)
    assert len(pv)==n, (weights,D,Q,m,Z,len(pv),n)
    cols=[points[j] for j in pv]
    value=det([col(c) for c in cols])
    assert value
    low=[i for i,a in enumerate(weights) if a==1]
    omitted=tuple(a for i,a in enumerate(weights) if not low or i!=low[0])
    xrank=len(index(omitted,D)) if low else 0
    # In these small tests we choose R <= m min_{high} a_i,
    # so all surviving terms involve low coordinates only.
    R=min((a*m for a in weights if a>1),default=2*m)
    if low:
        R=min(R,max(1,1+(n//2-len(indices))//xrank))
    rmax=len(indices)+(R-1)*xrank
    assert rmax<=n//2
    for p,e in prime_powers(Q):
        save=(n-rmax)*((e*R+3)//4)
        assert valuation(value,p)>=save
    # Use a nontrivial scalar form in every weight-one variable
    # to check the rank bound separately in characteristic 1000000007.
    def truncated_col(c):
        L=sum((2*i+1)*c[i] for i in low)
        return [choose(c,mu)*sum(pow(t*L,r,P)*pow(factorial(r),-1,P)
                    for r in range(R)) for t in range(m) for mu in indices]
    rr=len(pivots((truncated_col(c) for c in cols),n))
    assert rr<=rmax
    return n


def selection():
    """Verify compressed generators, residue groups and simultaneous minor clearing."""
    from itertools import permutations

    def determinant(cols):
        n = len(cols)
        total = 0
        for perm in permutations(range(n)):
            inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i))
            total += (-1)**inversions * prod(cols[i][perm[i]] for i in range(n))
        return total

    sizes = [0, 0, 0]
    primes = (2, 3, 5, 7)
    for Q in (11, 13, 17, 19, 23, 121, 143, 221):
        def residue(v, modulus):
            return prod(pow(p, e, modulus) for p, e in zip(primes, v)) % modulus

        # Raising the i-th rational to Q^i gains at least i levels.
        candidates = [v for v in product(range(-5, 6), repeat=4)
                      if all(v) and residue(v, Q) == 1]
        seed = [candidates[i] for i in pivots(candidates, 4)]
        assert len(seed) == 4
        for s in range(1, 5):
            vectors = [tuple(e * Q**i for e in v) for i, v in enumerate(seed[:s])]
            for mask in product((False, True), repeat=4):
                units = []
                group = {1}
                for j, keep in enumerate(mask):
                    if keep:
                        units.append(tuple(int(i == j) for i in range(4)))
                        old = set()
                        while old != group:
                            old = group.copy()
                            group.update(a * primes[j] % Q for a in old)
                tails = [tuple(e if not keep else 0 for e, keep in zip(v, mask))
                         for v in vectors]
                assert all(residue(t, Q) in group for t in tails)
                all_cols = units + tails
                basis = [all_cols[i] for i in pivots(all_cols, 4)]
                k = len(basis)
                assert s <= k <= len(units) + s
                rows = pivots(zip(*basis), k)
                assert len(rows) == k

                def minor(cols):
                    return determinant([[v[j] for j in rows] for v in cols])

                d = minor(basis)
                assert d
                targets = []
                for i, v in enumerate(vectors):
                    coeffs = [minor(basis[:j] + [v] + basis[j+1:]) for j in range(k)]
                    targets.append(coeffs)
                    assert all(sum(x * u[j] for x, u in zip(coeffs, basis)) == d * v[j]
                               for j in range(4))
                    mod = Q**(1+i)
                    assert residue(v, mod) == 1
                    assert prod(pow(residue(u, mod), x, mod)
                                for x, u in zip(coeffs, basis)) % mod == 1
                assert len(pivots(targets, k)) == s
                sizes[0] += 1
                sizes[1] += int(abs(d) > 1)
                sizes[2] += s
    assert sizes[1]
    return tuple(sizes)


if __name__=="__main__":
    print("PASS",good_primes(),"local exponent transfers and good prime coverage")
    print("PASS",local_expansions(),"scalar and weighted p-adic expansions")
    sizes=[grid_test(weights,D,Q,m)
           for weights,D in (((1,1),3),((2,1,1),3),((2,2),4),
                             ((2,1,1,1),2),((3,2,1),4))
           for Q in (2,6,15) for m in (3,5)]
    print("PASS",len(sizes),"graph minors, scalar ranks and determinant valuations,",
          "sizes",min(sizes),"to",max(sizes))
    print("PASS selections, nonunit determinants, congruences", selection())
