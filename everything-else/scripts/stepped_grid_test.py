"""Exact finite tests of Paper 26, §2.2–2.3."""
from math import comb, prod
from random import Random

P = 65521
assert all(P % k for k in range(2, 257))


def simplex(d, cap):
    """Tuples y with |y| <= cap, in order of degree."""
    if d == 0:
        if cap >= 0:
            yield ()
        return
    if d == 1:
        yield from ((x,) for x in range(cap + 1))
        return
    for degree in range(cap + 1):
        for head in simplex(d-1, degree):
            yield head + (degree-sum(head),)


def bprod(y, mu):
    return prod(comb(t, s) for t, s in zip(y, mu))


def xbin(n, a):
    return comb(n, a) if n >= 0 else (-1)**a * comb(-n+a-1, a)


def add_pivot(column, pivots):
    for i, x in enumerate(column):
        if not x % P:
            continue
        if i not in pivots:
            pivots[i] = [(w*pow(x, -1, P)) % P for w in column]
            return
        pivot = pivots[i]
        for j in range(i, len(column)):
            column[j] = (column[j] - x*pivot[j]) % P


def check(q, d, M, D, v):
    L = M+d
    assert len(v) == d
    assert all((v[i]+M+i) % L == 0 for i in range(d))
    B = (M+1)*(D+q-1)+L
    K = (B+L*q+M-1)//M
    A = [(a, mu) for a in range((D+q-1)//q) for mu in simplex(d,D-1-q*a)]
    E = list(simplex(d, (D-1)//4))
    z, c = 5, 11
    W = [101+4*i for i in range(d)]
    Arows, allrows = {}, {}
    complete = False
    for y in simplex(d, K):
        vy = sum(x*w for x,w in zip(y,v))
        m = K-sum(y)
        lo = -(vy//(L*q))
        hi = (M*m-vy)//(L*q)
        for x in range(lo,hi+1):
            j = L*q*x+vy
            assert 0 <= j <= M*m
            n = x+3*K
            Acol = [xbin(n,a)*bprod(y,mu) % P for a,mu in A]
            if j+M*sum(y) <= B:
                add_pivot(Acol.copy(),Arows)
            e = pow(z,n,P)*pow(c,m,P)*prod(pow(w,t,P) for w,t in zip(W,y))
            add_pivot(Acol+[e*bprod(y,beta)%P for beta in E],allrows)
        if len(allrows) == len(A)+len(E) and len(Arows) == len(A):
            complete = True
            break
    assert complete,(q,d,M,D,v,len(Arows),len(allrows))
    return len(A),len(E)


def check_minor(q,d,M,D,K):
    """Verify the inverse recursion by reconstructing arbitrary data."""
    L = M+d
    def cap(a):
        return min(D-q*a-1, K-(L*q*(a+1)+M-1)//M)
    def x0(y):
        return 2+sum((M+i)*y[i] for i in range(d))//(L*q)
    labs = list(reversed([(a,y) for a in range((D+q-1)//q) for y in simplex(d,cap(a))]))
    coeff = {(a,y): 1+sum(y)+a for a,y in labs}
    def fx(a,y,table):
        return sum(c*xbin(x0(y),b-a)*bprod(y,z) for (b,z),c in table.items() if b>=a)
    samples = {(a,y): fx(a,y,coeff) for a,y in labs}
    recovered = {}

    for a,y in sorted(labs,key=lambda ay:(-ay[0],sum(ay[1]))):
        recovered[a,y] = samples[a,y]-fx(a,y,recovered)
    assert recovered == coeff
    return len(labs)


if __name__ == "__main__":
    rng = Random(217)
    tests, rows, minor = 0,0,0
    for q,d,M,D in [
            (2,1,1,8),(3,2,2,8),(2,3,7,5),(3,3,3,5),
            (5,4,8,4),(2,5,4,4),(2,6,6,4),(3,6,12,4),
            (7,2,5,11),(2,2,30,12)]:
        for _ in range(3):
            v = [-(M+i)+(M+d)*rng.randrange(-q,q+1) for i in range(d)]
            a,e = check(q,d,M,D,v)
            rows += a+e
            tests += 1
        minor += check_minor(q,d,M,D,D+1)
    print("PASS",tests,"grids,",rows,"independent rows,",minor,"inverse coefficients")
