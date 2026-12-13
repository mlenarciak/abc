"""Exact replay of the p^14 cofactor lattice, local lines and quartic signs."""

from math import gcd, isqrt
from benchmark_paired_returns import fourth_powers, is_prime, principal_discrete_log, reduced_basis
from benchmark_weighted_lifts import divide, mul, norm
from benchmark_trace_reciprocity import jacobi


def bar(z):
    return z[0], -z[1]


def split_prime(p, u):
    a, b = p, u % p
    while b*b >= p:
        a, b = b, a % b
    c = isqrt(p-b*b)
    assert b*b+c*c == p
    for x, y in ((b,c), (c,b)):
        for r in (x,-x):
            for t in (y,-y):
                if t%2 == 0 and (r+t)%4 == 1 and (r+t*u)%p == 0:
                    return r,t
    raise AssertionError('missing primary prime')


def prime_to(k,a):
    while (d := gcd(k,a)) > 1:
        k //= d
    return k


def local_test(m,n,q,a,i):
    depth = 2*a
    while depth and m%q == n%q == 0:
        m //= q
        n //= q
        depth -= 1
    if not depth:
        return True
    plus, minus = (m+2*i*n)%q, (m-2*i*n)%q
    if not plus or not minus:
        return False
    fraction = -plus*pow(3*minus,-1,q)%q
    return pow(fraction,(q-1)//gcd(q-1,8),q) == 1


def candidates(b, prime_powers, ceiling):
    u = 13*29**b
    k = (u*u+1)//2
    assert u%1024 == 1 and u%5 == 2 and u%3 == 2 and k%48 == 1
    locals_ = []
    for q,a in prime_powers:
        assert is_prime(q) and k%q**a == 0 and k%q**(a+1) != 0
        locals_.append((q,a,u%q))
    assert jacobi(39,k) == -1
    hits = []
    for n in range(isqrt(ceiling)//2+1):
        radius = isqrt(ceiling-4*n*n)
        for m in range(1 if not n else -radius,radius+1):
            h = m*m+4*n*n
            if all(local_test(m,n,*args) for args in locals_) and jacobi(3*h,prime_to(k,3*h)) == 1:
                hits.append((h,m,n))
    return sorted(hits)


def first_transverse(hits):
    _,m,n = hits[0]
    return next(row for row in hits if row[1]*n != m*row[2])


def prime_norm_sign(b,m,n):
    """Exponent in {1,i,-1,-i} for [B/Z]_4 / [B/bar Z]_4 times -1."""
    h = m*m+4*n*n
    assert is_prime(h) and h%4 == 1
    u = 13*pow(29,b,2*h)%(2*h)
    a,c = (u+1)//2,(u-1)//2
    ex = []
    for t in (2*n,-2*n):
        i = -m*pow(t,-1,h)%h
        assert (i*i+1)%h == 0
        root = pow((a+i*c)%h,(h-1)//4,h)
        ex.append([1,i,h-1,(-i)%h].index(root))
    return tuple(ex),(2+ex[0]-ex[1])%4


def reduce_gauss(z,w):
    while True:
        if norm(w)<norm(z):
            z,w = w,z
        dot = z[0]*w[0]+z[1]*w[1]
        if 2*abs(dot)<=norm(z):
            return z,w
        step = (2*dot+norm(z))//(2*norm(z))
        w = (w[0]-step*z[0],w[1]-step*z[1])


def check_lattice(p,u,label):
    k = (u*u+1)//2
    assert k%p**2 == 0 and k%p**3 and p>7 and u%2
    s = k//p**2
    pi = split_prime(p,u)
    pi2 = mul(pi,pi)
    pi4 = mul(pi2,pi2)
    pi8 = mul(pi4,pi4)
    a,b0 = pi8
    assert b0%2 == 0
    b = b0//2
    eta = divide((u,k-1),pi4)
    assert norm(eta) == s*s
    pmod = p**14
    X,Y = fourth_powers(u%pmod,pmod)
    slope = principal_discrete_log(X,Y,p,14)
    vectors = reduced_basis(slope,p**12)
    for w in vectors:
        assert pow(X,w[0],pmod)*pow(Y,w[1],pmod)%pmod == 1
        v = divide(w,pi4)
        x,y = mul(bar(eta),v)
        m,twon = divide((x,2*y),pi8)
        assert twon%2 == 0
        n = twon//2
        assert (x,y) == (a*m-4*b*n,b*m+a*n)
        if s%5 == 0:
            assert (m-u*n)%5 == 0
        if s.bit_length()<1000:
            h = m*m+4*n*n
            assert x*x+4*y*y == p**8*h == norm(v)*s*s+3*y*y
            assert 4*norm(w)*s*s >= p**12*h
            assert jacobi(3*h,prime_to(k,3*h)) == 1
    print(f'{label}: p={p}, pi={pi}, s bits={s.bit_length()}, shortest squared length={norm(vectors[0])}')
    # Compute the exact least multiple of (2,1) without a modular inverse modulo s².
    # The denominator d divides both s² and the Gaussian norm of x0+i y0.
    x0,y0 = 2*a-4*b,2*b+a
    modulus = s*s
    cap = gcd(pow(s,2,norm((x0,y0))),norm((x0,y0)))
    ismall = (u%cap)*(1+k%cap)%cap
    d = gcd(cap,x0-ismall*y0)
    line_index = modulus//d
    scaled = mul(pi4,mul((x0,y0),eta))
    assert all(v%d == 0 for v in scaled)
    wr,wt = (v//d%(p**12) for v in scaled)
    assert pow(X,wr,pmod)*pow(Y,wt,pmod)%pmod == 1
    print(f'  least k on (2k,k) is s²/{d}')
    if label == 'original b=182499':
        assert s%941 == 0 and s%941**2 and line_index%941**2 == 0
    if s.bit_length()>1000:
        return d
    i = u*(1+k)%modulus
    assert (i*i+1)%modulus == 0 and (i-u)%s == 0
    left,right = a-i*b,-4*b-i*a
    g = gcd(left,modulus)
    assert gcd(g,right) == 1
    l = modulus//g
    gen = (-right*pow(left//g,-1,l))%l
    def to_exponent(m,n):
        x,y = a*m-4*b*n,b*m+a*n
        assert (x-i*y)%modulus == 0
        return mul(pi4,divide((x,y),bar(eta)))
    u1,u2 = to_exponent(l,0),to_exponent(gen,g)
    assert abs(u1[0]*u2[1]-u1[1]*u2[0]) == p**12
    assert [norm(z) for z in reduce_gauss(u1,u2)] == [norm(z) for z in vectors]
    assert line_index == modulus//gcd(modulus,2*left+right)
    to_exponent(2*line_index,line_index)
    print(f'  full kernel agrees; exact least positive k on (2k,k) is {line_index}')
    return line_index


def exact_line_denominator(b,p):
    """Use small residues for the exact least multiple s²/d on (2,1)."""
    u = 13*pow(29,b,p**3)%p**3
    assert (u*u+1)%p**2 == 0 and (u*u+1)%p**3
    pi8 = split_prime(p,u)
    for _ in range(3):
        pi8 = mul(pi8,pi8)
    a,t = pi8
    x,y = 2*a-2*t,a+t
    h = norm((x,y))
    modulus = 2*p*p*h
    u = 13*pow(29,b,modulus)%modulus
    s = (u*u+1)%modulus//(2*p*p)
    cap = gcd(s*s,h)
    i = u*(1+s*p*p)%cap
    return gcd(cap,x-i*y)


def main():
    assert __debug__
    for b,factors,limit in ((227,[(5,1),(613,1),(794215501,1)],617),(483,[(5,2),(6358997,1)],797),(739,[(5,1),(61,1)],292)):
        hit = candidates(b,factors,limit)
        print(f'b={b} first and first transverse:',hit[0],first_transverse(hit),'first scores:',hit[:12])
        if b==227:
            assert hit[0] == (17,-1,2) and first_transverse(hit) == (617,-19,8)
        if b==483:
            assert hit[0] == (8,2,1) and first_transverse(hit) == (353,-17,4)
            assert [z for z in hit if z[1] != 2*z[2]][:2] == [(353,-17,4),(797,11,13)]
        if b==739:
            assert hit[0] == (97,9,2) and first_transverse(hit) == (292,16,3)
    for data,expected in (((739,9,2),((0,2),0)),((483,-17,4),((2,0),0)),((227,-1,2),((2,0),0))):
        assert prime_norm_sign(*data) == expected
        print('quartic reciprocity',data,expected)
    # True positive and negative local tests on actual benchmark rows.
    for b,p,expected in ((45283,61,-1),(182499,101,1)):
        u = 13*29**b
        assert jacobi(6,p) == expected and (u*u+1)%p**2 == 0 and p**4<29**(3*b)
        assert pow(29,p-1,p*p) != 1
        assert b>=227 and (b-227)%256 == 0
        check_lattice(p,u,f'original b={b}')
    for b,q,allows in ((227,613,False),(227,794215501,False),(739,61,False),(182499,941,False),(483,6358997,True),(483,5,True)):
        u = 13*pow(29,b,q**3)%q**3
        assert (u*u+1)%q == 0
        D = -u*pow(3,-1,q)%q
        assert (pow(D,(q-1)//4,q)==1) == allows
        print(f'original b={b}, q={q}, D fourth power: {allows}')
    for b,p,d in ((26598883,197,745),(42256099,149,9985)):
        assert (b-227)%256 == 0 and exact_line_denominator(b,p) == d
        print(f'original b={b}, p={p}, exact line multiplier s²/{d}')
    for p,u in ((37,117),(3229937,3467168497),(20976502479253,13*9273413118746149)):
        check_lattice(p,u,'small or modified-base control')


if __name__ == '__main__':
    main()
