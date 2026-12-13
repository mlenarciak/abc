"""Exact controls for Note 97. Python 3.9+, no third-party modules."""
from math import gcd, isqrt, lcm
from collections import Counter

count = Counter()


def v(n, p):
    assert n != 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


# In the ideal (a,b+sqrt(m)), b is represented in sqrt(m)-a < b < sqrt(m).
def reduce_ideal(m, a, b):
    t = isqrt(m)
    for _ in range(10*m.bit_length()):
        assert a > 0 and (m-b*b) % a == 0
        b += a*((t-b)//a)
        if b > 0 and a <= t+b:
            assert gcd(a, 2*b, (m-b*b)//a) == 1
            return a, b
        a, b = abs((m-b*b)//a), -b
    raise AssertionError((m,a,b))


def principal_cycle(m):
    t = isqrt(m)
    I = (1,t)
    cycle = set()
    while I not in cycle:
        cycle.add(I)
        a,b = I
        I = reduce_ideal(m, (m-b*b)//a, -b)
    assert I == (1,t)
    return cycle


def multiply_prime(m, I, q, c):
    """Multiply a reduced ideal by (q,c+sqrt(m)), and reduce."""
    a, b = I
    assert (c*c-m) % q == 0
    if a % q != 0:
        k = (c-b)*pow(a,-1,q) % q
        a,b = a*q,b+a*k
    elif (b+c) % q == 0:
        # Cancel a rational factor q from opposite prime orientations.
        a //= q
    else:
        assert (b-c) % q == 0 and q != 2
        k = (m-b*b)//a * pow(2*b,-1,q) % q
        a,b = a*q,b+a*k
    return reduce_ideal(m,a,b)


def prime_order(m,g,q,limit):
    cycle = principal_cycle(m)
    I = (1,isqrt(m))
    c = 0 if q == 2 else -pow(g,-1,q) % q
    for j in range(1,limit+1):
        I = multiply_prime(m,I,q,c)
        if I in cycle:
            return j
    return None


def relation(m,g,n):
    I = (1,isqrt(m))
    for q in [2,13]+[29]*n:
        c = 0 if q == 2 else -pow(g,-1,q) % q
        I = multiply_prime(m,I,q,c)
    assert I in principal_cycle(m)
    count["ideal identities"] += 1


K = 32


def ll(x):
    """Integer lower bound on K log2 x."""
    assert x > 0
    return (x**K).bit_length()-1


def ul(x):
    return ll(x)+1


def class_limit(U,m):
    """Strict upper bound for the strengthened RHS from the ramified factor 2."""
    return (19 * (ul(m)-K)**3 // (216 * ll(2*U) * ll(13) * ll(29))) + 1


def coefficients(m,g,n,r,s,E,F):
    """Verify local denominator divisibility after clearing ρ and ε powers."""
    U = 13*29**n
    def mul(x,y):
        return x[0]*y[0]+m*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    def power(x,d):
        a,b = (1,0),x
        while d:
            if d&1: a = mul(a,b)
            d >>= 1
            if d: b = mul(b,b)
        return a
    if E == n*F:
        return
    A = abs(r*r-m*s*s)
    B = A//(29**abs(E)*13**abs(F))
    for d,j,k in [(1,0,0),(2,-1,1),(3,2,-1),(5,-1,2),(5,0,4),(9,2,-3)]:
        beta = power((r,s),d)
        eps = power((U,g) if j>=0 else (-U,g),abs(j))
        rho = power((U-1,g if k>=0 else -g),abs(k))
        x,y = mul(mul(beta,eps),rho)
        scale = 2**(abs(k)//2)
        assert x and y
        for q,a,b in [(29,E,n),(13,F,1)]:
            f0 = d*max(a,0)+max(k,0)*b
            f1 = d*max(-a,0)+max(-k,0)*b
            L = min(f0,f1)
            assert min(v(x,q),v(y,q)) == L
            scale *= q**L
        assert x%scale == 0 and y%scale == 0
        x,y = x//scale,y//scale
        assert abs(x*x-m*y*y) == 2**(abs(k)%2)*B**d*13**abs(d*F+k)*29**abs(d*E+n*k)
        count["coefficient checks"] += 1


def check_norm(U,m,g,n,r,s,expanded=False):
    assert gcd(r,s)==1 and r*s
    A = abs(r*r-m*s*s)
    if A==1:
        return
    e,f = v(A,29),v(A,13)
    E = -e if e and (g*r+s)%29 else e
    F = -f if f and (g*r+s)%13 else f
    B = A//(29**e*13**f)
    if E!=n*F:
        w = n*ll(B)+abs(n*F-E)*ll(13)
        assert 216*ll(2*U)*ll(U)*w >= 19*n*(ul(m)-K)**3
        assert 80*w >= n*ul(2*U+1)
        count["3D exterior checks"] += 1
        if E and F: count["both split primes"] += 1
        if 1<A<m and E: count["proper norms with 29"] += 1
        if expanded: coefficients(m,g,n,r,s,E,F)


def pell_checks(U,m,g,n):
    """Check all proper convergents before norm -1 in these rows."""
    t = isqrt(m)
    P,Q,a = 0,1,t
    r0,r1,s0,s1 = 0,1,1,0
    for _ in range(10*U.bit_length()):
        r,s = a*r1+r0,a*s1+s0
        A = abs(r*r-m*s*s)
        P = a*Q-P
        Q = (m-P*P)//Q
        assert Q==A
        if A==1:
            assert (r,s)==(U,g)
            count["Pell periods"] += 1
            return
        assert A<m
        check_norm(U,m,g,n,r,s,True)
        count["proper convergents"] += 1
        r0,r1,s0,s1 = r1,r,s1,s
        a = (t+P)//Q
    raise AssertionError((U,m,g,n))


def check_row(n,g,h=None,h13=None,in_29=None):
    U = 13*29**n
    m = (U*U+1)//(g*g)
    assert U*U+1 == m*g*g and m%8==2
    assert prime_order(m,g,2,2)==2
    relation(m,g,n)
    if h is not None:
        assert h%2==0 and prime_order(m,g,29,h)==h
        assert prime_order(m,g,13,h13)==h13
        I=(1,isqrt(m))
        for _ in range(h//2):
            I=multiply_prime(m,I,29,-pow(g,-1,29)%29)
        in_group = multiply_prime(m,I,2,0) in principal_cycle(m)
        assert in_group==in_29
        if m%5==0:
            assert not in_group and h13==lcm(2,h//gcd(h,n))
        H = h if in_group else 2*h
        # The exact base-2 tests conservatively overestimate the RHSs.
        assert 12*ll(2*U)*H*ll(13)*ll(29) >= ul(m)**3
        assert 24*ll(2*U)*h*ll(13)*ll(29) >= ul(m)**3
        assert h>=class_limit(U,m) and 80*h*ll(13) >= n*ul(2*U+1)
        print(f"n={n} g={g} m={m} h29={h} h13={h13} H={H} P2_in_29={in_group}",flush=True)
        count["complete class orders"]+=1
    else:
        limit=class_limit(U,m)
        assert 80*limit*ll(13) >= n*ul(2*U+1)
        assert prime_order(m,g,29,limit) is None
        print(f"n={n} g={g} log2m_floor={m.bit_length()-1} checked_h29>{limit}",flush=True)
        count["large class prefixes"]+=1
    pell_checks(U,m,g,n)
    # Construct norms near sqrt(m), including prescribed split orientations.
    t = isqrt(m)
    for s in (1,2,3,5,7,11):
        for d in (1,13,29,13*29,29**2,13**2*29):
            for sign in (-1,1):
                r = t*s + ((sign*s*pow(g,-1,d)-t*s)%d)
                if gcd(r,s)==1:
                    check_norm(U,m,g,n,r,s,s==1)
    # For ρ the two differences are 1 and n. Formula (1) would fail
    # without excluding this direction on the two large rows.
    assert (U-1)**2-m*g*g == -2*U
    if n>=227:
        assert 80*K < ll(2*U)
        assert 2*(ll(m)-K) >= ul(2*U+1)
        count["essential exclusions"] += 1


if __name__ == "__main__":
    for row in ((1,1,4,4,False),(2,1,218,218,False),
                (3,1,2288,2288,False),(3,5,2288,2288,False),
                (3,25,1144,1144,True),(4,1,361712,90428,False),
                (227,1),(483,5)):
        check_row(*row)
    assert count["proper norms with 29"]>0
    assert count["both split primes"]>0
    for k in sorted(count): print(k,count[k])
