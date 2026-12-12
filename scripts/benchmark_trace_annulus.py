"""Exact local annulus checks for the period-nine trace 26*29^739."""

from collections import Counter
from fractions import Fraction
from math import gcd


TARGET = 26*29**739


def chart(x, t, m):
    z = x % m
    t %= m
    l = (1+6*z**2+4*t*z**3+(t*t+1)*z**4) % m
    b = (1+10*z*z+10*t*z**3+5*(t*t+1)*z**4+(t**3+2*t)*z**5) % m
    w = (1+t*z-z*z) % m
    j = ((w*l*l-b*b)*pow(z,-1,m)) % m  # The annulus has unit z.
    a = z*pow(b,3,m)*pow(l,-4,m) % m
    r = j*pow(l,4,m)*pow(b,-5,m) % m
    p = pow(b,4,m)*pow(l,-5,m) % m
    f = w*l*l*pow(b,-2,m) % m
    lp = (12*z+12*t*z*z+4*(t*t+1)*z**3) % m
    bp = (20*z+30*t*z*z+20*(t*t+1)*z**3+5*(t**3+2*t)*z**4) % m
    slope = ((t-2*z)*l*l+2*w*l*lp-2*w*l*l*bp*pow(b,-1,m))*pow(b,-2,m) % m
    return a, r, p, f, slope


def word(a,r,mod=None,k=4):
    f = 1+a*r
    x,y,z,d = 1,0,0,1
    for j in range(k):
        e = j//2 if j % 2 == 0 else k-1-j//2
        digit = a*(pow(f,e,mod) if mod else f**e)
        x,y,z,d = x*digit+y,x,z*digit+d,z
        if mod:
            x %= mod
            z %= mod
    p,off = x*x+y*y,x*z+y*d
    t = (a*(pow(f,k,mod) if mod else f**k)+r)*p+2*off
    return (p % mod, t % mod) if mod else (p,t)


def lift_f(sign,f,t,n):
    x, j = sign, 1
    while j<n:
        j = min(2*j,n)
        mod = 29**j
        _,_,_,actual,derivative = chart(x,t,mod)
        x = (x-(actual-f)*pow(derivative,-1,mod)) % mod
        assert chart(x,t,mod)[3] == f%mod
    return x


def check_images():
    mod = 29**7
    units = {i for i in range(29**2) if i%29}
    target_p = {-10*pow(i,4,29**2) % (29**2) for i in units}
    assert {i%29 for i in target_p} == {2,3,11,14,17,19,21}
    for sign in (-1,1):
        counts_p,counts_v,counts_f = Counter(), Counter(), Counter()
        for u in units:
            a,r,p,f,_ = chart(sign+29*u,TARGET,mod)
            assert word(a,r,mod) == (p,TARGET%mod)
            assert (1+a*r)%mod == f
            E = 4*(p-2)+5*(r*r-1)
            assert (p-2 + 10*f**4-8*f**5) % (29**6) == 0
            assert (r*r-1 - 8*f**4+10*f**5) % (29**6) == 0
            counts_f[f//29%(29**2)] += 1
            counts_p[(p-2)//(29**4)%(29**2)] += 1
            counts_v[E//(29**5)%(29**2)] += 1
        assert counts_f == Counter({i:1 for i in units})
        assert counts_p == Counter({i:4 for i in target_p})
        assert counts_v == Counter({i:1 for i in units})
    for sign in (-1,1):
        for t in (TARGET,-TARGET):
            mod = 29**751
            f = 29*13 + 29**746
            x = lift_f(sign,f,t,751)
            a,r,p,actual,derivative = chart(x,t,mod)
            assert x%29 == sign%29 and actual == f
            assert word(a,r,mod) == (p,t%mod) and (1+a*r)%mod==f
            assert derivative%29 == -sign*pow(2,-1,29)%29


def series_mul(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(6)]


def series(coefficients, exp):
    a = [Fraction(x) for x in coefficients]+[Fraction(0)]*(6-len(coefficients))
    one = [Fraction(1)]+[Fraction(0)]*5
    if exp < 0:
        inv = [1/a[0]]
        for j in range(1,6):
            inv.append(-sum(a[i]*inv[j-i] for i in range(1,j+1))/a[0])
        a,exp = inv,-exp
    z = one
    for _ in range(exp):
        z = series_mul(z,a)
    return z


def check_expansions():
    l,b=[8,-8,1],[16,-20,5]
    p = series_mul(series(b,4),series(l,-5))
    r2 = series([1,-1],1)
    for coeffs, exponent in [([4,-1],2),([64,-96,36,-1],2),(l,8),(b,-10)]:
        r2 = series_mul(r2,series(coeffs,exponent))
    assert p == [2,0,0,0,Fraction(-5,128),Fraction(-9,128)]
    assert r2 == [1,0,0,0,Fraction(1,32),Fraction(27,512)]


def check_general_k():
    for k in range(2,13):
        for ell in (3,5,7,13,29):
            m = ell**(k+2)
            # At trace zero B_n(w)=((w+1)^n+(w-1)^n)/2.
            w = Fraction(1,1+ell)
            bn = lambda n: ((w+1)**n+(w-1)**n)/2
            v = bn(k+1)/bn(k)
            aa = v**(k-1)/bn(k)
            ff = (w*w-1)/(v*v)
            rr = (ff-1)/aa
            red = lambda x: x.numerator*pow(x.denominator,-1,m)%m
            a,r = red(aa), red(rr)
            f = (1+a*r)%m
            p,t = word(a,r,m,k)
            assert t==0 and f%ell==0 and f%(ell*ell)!=0
            assert (r*r-1 - 2*k*f**k+2*(k+1)*f**(k+1))%m==0
            assert (p-2 + 2*(k+1)*f**k-2*k*f**(k+1))%m==0
            cancel = k*(p-2)+(k+1)*(r*r-1)
            assert (cancel+2*(2*k+1)*f**(k+1))%m==0


def chart_exact(x):
    t=TARGET
    l=1+6*x*x+4*t*x**3+(t*t+1)*x**4
    b=1+10*x*x+10*t*x**3+5*(t*t+1)*x**4+(t**3+2*t)*x**5
    f=(1+t*x-x*x)*l*l/(b*b)
    a=x*b**3/l**4
    return a, (f-1)/a, f, b**4/l**5


def nearby_parameter(sign):
    lo, hi=10**25, 10**27
    while hi-lo>1:
        mid=(lo+hi)//2
        if word(mid,sign*mid)[1] < TARGET:
            lo=mid
        else:
            hi=mid
    a,r=lo,sign*lo
    f=1+a*r
    x,y,z,d=1,0,0,1
    for digit in (a,a*f**3,a*f,a*f*f):
        x,y,z,d=x*digit+y,x,z*digit+d,z
    return Fraction(a,x*x+y*y-a*(x*z+y*d))


def witness(real_sign, local_sign):
    local_modulus=29**4
    other_modulus=2*3*5*7*13
    m=other_modulus*local_modulus
    x29=lift_f(local_sign,29*3,TARGET,4)
    residue=other_modulus*(x29*pow(other_modulus,-1,local_modulus)%local_modulus)
    base=nearby_parameter(real_sign)
    denominator=m*base.denominator*10**40+1
    numerator=residue+m*((base.numerator*denominator-residue*base.denominator)//(m*base.denominator))
    parameter=Fraction(numerator,denominator)
    a,r,f,p=chart_exact(parameter)
    assert 10**25<a<10**27 and 10**25<real_sign*r<10**27
    assert gcd(a.denominator*r.denominator*f.denominator*p.denominator,m)==1
    assert gcd(p.numerator,m)==1
    assert a.numerator%2==r.numerator%2==0
    assert f.numerator*pow(f.denominator,-1,local_modulus)%local_modulus==29*3
    assert word(a,r)==(p,TARGET)
    return parameter,a,r


def integral_first_coordinate(trace_half, a, b):
    """Check the primitive homogeneous Appell formulas on a nonintegral point."""
    assert b > 0 and b % 2 == 0 and gcd(a, b) == 1
    t = 2*trace_half
    n0 = trace_half**2 + 1
    x = a+trace_half*b
    g = gcd(x, n0)
    b4 = a**4+6*a*a*b*b+4*t*a*b**3+(t*t+1)*b**4
    b5 = a**5+10*a**3*b*b+10*t*a*a*b**3+5*(t*t+1)*a*b**4+(t**3+2*t)*b**5
    aa = Fraction(b*b5**3, b4**4)
    if aa.denominator != 1 or b5 == 0:
        return None
    h, rem = divmod(b5, g**4)
    assert rem == 0 and b4 == g**3 and n0 % (g*g) == 0
    n = (x//g)**2-(n0//(g*g))*b*b
    assert gcd(n, h) == 1 and (n-h*h) % b == 0
    f = Fraction(n, h*h)
    rr = (f-1)/aa
    p = Fraction(b5**4, b4**5)
    assert aa == b*h**3 and p == g*h**4 and rr.denominator == abs(h)**5
    assert word(aa, rr) == (p, t)
    return aa, rr, p, h


def check_denominator():
    assert integral_first_coordinate(239, 29, 2) == (250, Fraction(-12,3125), 105625, 5)
    t = 102566070053086131298
    assert integral_first_coordinate(t//2, 281155248267, 2) == (54, Fraction(4,243), 149193709204876569, 3)
    print('Exact negative and positive controls have an integral first coordinate and reduced second denominators 5^5 and 3^5.')


if __name__ == '__main__':
    check_denominator()
    check_expansions()
    check_general_k()
    check_images()
    for sign in (-1,1):
        witness(sign,sign)
        a,b = 10**25, 10**27
        assert word(a,sign*a)[1] < TARGET < word(b,sign*b)[1]
    print('Exact fifth-order expansions, 55 general word controls, 1,624 annulus '
          'classes, four lifts modulo 29^751, and two rational exact trace witnesses passed.')
