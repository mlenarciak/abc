"""Two rational exceptions to the asymptotic matrix ratio. Python 3 stdlib.

All inequalities below use rational endpoints. The witnesses use integral
matrices, a Smith form at finite primes, and density for the real choice.
"""
from fractions import Fraction as Q
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def narrow(x, k=32):
    v = 10**k
    a = int(v*x)
    return Q(a, v), Q(a+1, v)


def root(x):
    assert x >= 0
    v = 10**32
    a = isqrt(int(v*v*Q(x)))
    lo, hi = Q(a, v), Q(a+1, v)
    assert lo**2 <= x < hi**2
    return lo, hi


def small_log(x):
    assert 1 <= x <= 2
    y = (x - 1) / (x + 1)
    n = 20
    a = sum(2 * y**i / i for i in range(1, 2*n, 2))
    b = a + 2 * y**(2*n+1) / ((2*n+1) * (1 - y*y))
    return narrow(a, 18)[0], narrow(b, 18)[1]


def logs(x):
    x = Q(x)
    assert x >= 1
    k = 0
    while x > 2:
        x /= 2
        k += 1
    a, b = small_log(x)
    u, v = small_log(Q(2))
    return a + k*u, b + k*v


def maximum(d, P, D):
    # max (P+u D)^d / d^(d/2) sqrt(1-u^2)
    assert P > 0 and D > 0
    a, b = Q(P), Q(D)
    r, s = root(a*a + 4*d*(d+1)*b*b)
    u, v = 2*d*b/(a+s), 2*d*b/(a+r)
    lower = ((a+u*b)**2 / d)**d * (1-v*v)
    upper = ((a+v*b)**2 / d)**d * (1-u*u)
    return root(lower)[0], root(upper)[1]

def first():
    eps = Q(".134")
    # n >= 8, then 4 <= n <= 7
    assert logs(maximum(1,1,1)[1])[1] < eps * logs(8)[0]
    for n in range(4,8):
        assert logs(maximum(1,n,n-1)[1]/n)[1] < eps*logs(n)[0]
    for n, lower, upper in [(2, "1.097", "1.101"), (3, "1.1585", "1.162")]:
        lower, upper = Q(lower), Q(upper)
        assert logs(lower)[1] < eps*logs(n)[0]
        assert maximum(1,n,n-1)[1] < upper*n
        assert maximum(1,n-1,n)[1] < lower*n
        assert maximum(1,n,(n-1)*Q(".97"))[1] < lower*n
        assert n*upper/lower < n+Q(".01")
        # No missing case D=1, P=3.
        if n == 3:
            assert maximum(1,3,1)[1] < lower*n
        low = n**3*(n-1)*Q(".97")*lower
        high = (n-1)*(n+Q(".01"))**2*n*upper
        assert low > (8 if n==2 else 60)
        assert high < (9 if n==2 else 64)

    assert Q(62,16) > Q("3.8")
    assert Q(62,9)/Q("1.1585") < Q("5.947")
    assert logs(Q(62)/Q("5.946"))[1] < Q("2.134")*logs(3)[0]
    def cost2(L):
        a,b = root(L*L-4*62**2)
        return L+81-18*root((L+b)/2)[1], L+81-18*root((L+a)/2)[0]
    assert min(cost2(i)[0] for i in [158,165]) > Q("5.946")**2
    assert cost2(164)[1] < Q("5.946")**2
    def two_squares(k):
        return any(isqrt(k-i*i)**2 == k-i*i for i in range(isqrt(k)+1))
    candidates = [i for i in range(159,165)
                  if two_squares(i+124) and two_squares(i-124)]
    assert candidates == [164]
    A = (7,9,-3,5)
    assert sum(i*i for i in A) == 164 and gcd(*A)==1
    assert A[0]*A[3]-A[1]*A[2] == 62
    a,b = cost2(164)
    lo,hi = logs(3)
    assert 5*logs(62**2/b)[0]/hi > Q("21.3412044608")
    assert 5*logs(62**2/a)[1]/lo < Q("21.3412044609")
    print("First endpoint in (21.3412044608, 21.3412044609)")


def second():
    eps = Q(".005846630")
    assert logs(maximum(2,1,1)[1])[1] < eps * logs(500)[0]
    possible = []
    for n in range(2,500):
        v = maximum(2,n,n-1)[1]/n**2
        if v>1 and logs(v)[1] >= eps*logs(n)[0]:
            possible.append(n)
    assert possible == [137]
    n = 137
    a,b=logs(n)
    for P,D in [(137,135),(136,137)]:
        v=maximum(2,P,D)[1]/n**2
        assert logs(v)[1] < eps*a
    x,y=maximum(2,137,136)
    assert logs(x/n**2)[0] > Q(".005846639860")*b
    assert logs(y/n**2)[1] < Q(".005846639861")*a
    c = 22040
    A = (1215,22004,-13908,381)
    K = A[0]*A[3]-A[1]*A[2]
    L = sum(i*i for i in A)
    assert (K,L)==(306494547,679229866)
    N = c*K
    assert gcd(*A)==1 and gcd(K,c)==1
    assert N%136==0 and gcd(137,N)==1
    p,q = root(L*L-4*K*K)
    assert 0 < (L-q)/2 < (L-p)/2 < c*c
    t0,t1 = root(c*c+(L+p)/2)[0],root(c*c+(L+q)/2)[1]
    assert 137**2 < t0 < t1
    m0 = (L-q)/2 + (t0-137**2)**2
    m1 = (L-p)/2 + (t1-137**2)**2
    assert Q("18631.99923")**2 < m0 < m1 < (136*137)**2
    assert 5*logs(N*N/m1)[0]/b > Q("40.0584663063")
    assert 5*logs(N*N/m0)[1]/a < Q("40.0584663064")
    print("Second endpoint in (40.0584663063, 40.05846639861)")
    print("Only (P,D)=(137,136) can improve this witness")


first()
second()
print("PASS")
