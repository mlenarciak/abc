"""Exact cancellation, weighted shell counts and the first failed local layer."""

from collections import defaultdict
from math import gcd, isqrt
from benchmark_lift_lattices import beta, fourth_powers, valuation


def norm(v):
    return v[0]**2 + v[1]**2


def mul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def divide(a, b):
    x, y = mul(a, (b[0], -b[1]))
    d = norm(b)
    assert x % d == y % d == 0
    return x // d, y // d


def principal_power(value, n, k):
    assert (value-1) % k == 0
    # The fourth and higher binomial terms vanish modulo k^4 for every signed n.
    w, modulus = (value-1) // k, k**3
    two = n * (n-1) // 2
    three = n * (n-1) * (n-2) // 6
    result = n*w + k*two*pow(w, 2, modulus) + k*k*three*pow(w, 3, modulus)
    return 1 + k*(result % modulus)


def residual_units(u):
    k = (u*u+1)//2
    modulus, k3 = k**4, k**3
    x, y = fourth_powers(u, modulus)
    first = principal_power(x, u, k) * principal_power(y, k-1, k) % modulus
    second = principal_power(x, 1-k, k) * principal_power(y, u, k) % modulus
    if u.bit_length() < 1000:
        assert first == pow(x, u, modulus) * pow(y, k-1, modulus) % modulus
        assert second == pow(x, 1-k, modulus) * pow(y, u, modulus) % modulus
    assert (first-1) % k3 == (second-1) % k3 == 0
    assert (first-1)//k3 == -4*pow(3*u, -1, k) % k
    assert (second-1)//k3 == -8*pow(3, -1, k) % k
    return first, second


def weighted_shells(u, limit):
    k = (u*u+1)//2
    k3, modulus = k**3, k**4
    first, second = residual_units(u)
    radius = isqrt(limit)
    px = {x: pow(first, x, modulus) for x in range(-radius, radius+1)}
    py = {y: pow(second, y, modulus) for y in range(-radius//2, radius//2+1)}
    reps, moments = defaultdict(int), defaultdict(int)
    for x, xx in px.items():
        for y, yy in py.items():
            n = x*x + 4*y*y
            if not 1 <= n <= limit:
                continue
            residue = xx*yy % modulus
            assert (residue-1) % k3 == 0
            moment = gcd(k, (residue-1)//k3)
            assert moment == gcd(k, x+2*u*y)
            moments[n] += moment
            reps[n] += 1
    phi = list(range(limit+1))
    for ell in range(2,limit+1):
        if phi[ell] == ell:
            for idx in range(ell,limit+1,ell):
                phi[idx] -= phi[idx]//ell
    predicted = defaultdict(int)
    for d in range(1,limit+1):
        if k % d == 0:
            for n in range(d,limit+1,d):
                predicted[n] += phi[d] * reps[n//d]
    assert all(predicted[n] == moments[n] for n in range(1,limit+1))


def oriented(u, d):
    if d == (u*u+1)//2:
        generator = ((u-1)//2, -(u+1)//2)
        return mul((0,1), generator) if generator[1] % 2 else generator
    for y in range(0,isqrt(d)+1,2):
        x = isqrt(d-y*y)
        if x*x+y*y == d:
            for real in (x,-x):
                if (real+u*y) % d == 0:
                    return real,y
    raise AssertionError('missing oriented generator')


def weighted_483(u):
    k = (u*u+1)//2
    for d in (5,25,6_358_997,25*6_358_997,k):
        a, even = oriented(u,d)
        assert norm((a,even)) == d and a%2 and even%2 == 0
        b = even//2
        for m,n in ((1,0),(0,1),(3,-5),(-1,2)):
            x,y = a*m-4*b*n,b*m+a*n
            assert (x+2*u*y) % d == 0 and x*x+4*y*y == d*(m*m+4*n*n)
            r,t = mul((u,k-1),(x,y))
            assert (r+beta(u,k*k*d)*t) % (k*k*d) == 0
            assert 4*norm((r,t)) >= k*k*d


def shortest(beta_value, modulus):
    first, second = (modulus,0),(-beta_value,1)
    while True:
        if norm(second) < norm(first):
            first, second = second, first
        dot = first[0]*second[0] + first[1]*second[1]
        den = norm(first)
        if 2*abs(dot) <= den:
            break
        multiple = (2*dot+den)//(2*den)
        second = second[0]-multiple*first[0], second[1]-multiple*first[1]
    assert abs(first[0]*second[1]-first[1]*second[0]) == modulus
    # In a Gauss-reduced basis, |y|>=2 forces perpendicular length >=sqrt(3)|first|.
    # At |y|=1 the centered projection makes second minimal, and |second|>=|first|.
    assert norm(first) <= norm(second) and 2*abs(dot) <= norm(first)
    assert (first[0]+beta_value*first[1]) % modulus == 0
    return first


def local(u, p, expected=None):
    k = (u*u+1)//2
    s, rem = divmod(k,p*p)
    assert rem == 0 and gcd(s,p) == 1
    pi = oriented(u,p)
    pi2 = mul(pi,pi)
    pi4 = mul(pi2,pi2)
    eta = (u,k-1)
    eta_s = divide(eta,pi4)
    assert norm(eta_s) == s*s
    modulus = p**6
    w = shortest(beta(u,modulus),modulus)
    if expected is not None:
        assert norm(w) == expected
    z = divide(w,pi4)
    x,y = mul((eta_s[0],-eta_s[1]),z)
    assert mul(eta,(x,y)) == (s*s*w[0],s*s*w[1])
    assert (x+2*u*y) % (p*p) == 0 and x*x+4*y*y >= p*p
    assert 4*s*s*norm(w) >= p**6
    first, second = fourth_powers(u,p**8)
    assert pow(first,w[0],p**8)*pow(second,w[1],p**8) % p**8 == 1
    if s**3 <= 85**3*p*p:
        assert 170**6*norm(w)**3 >= p**14


def principal_log(value, p, precision):
    modulus, z = p**precision, (value-1) % (p**precision)
    assert z % (p*p) == 0
    result = 0
    # For n>precision, v_p(z^n/n)>=2n-v_p(n)>=n, so the entire tail vanishes.
    for n in range(1,precision+1):
        part = p**valuation(n,p)
        term = z**n // part * pow(n//part,-1,modulus)
        result += term if n % 2 else -term
    return result % modulus


def deep_local(u,p):
    k = (u*u+1)//2
    assert valuation(k,p) == 2
    s = k//(p*p)
    precision = 16
    logarithm_modulus = p**precision
    first, second = fourth_powers(u,logarithm_modulus)
    lx = principal_log(first,p,precision)
    ly = principal_log(second,p,precision)
    assert valuation(lx,p) == valuation(ly,p) == 2
    slope_modulus = p**(precision-2)
    slope = (ly//(p*p)) * pow(lx//(p*p),-1,slope_modulus) % slope_modulus
    assert slope % (p**6) == beta(u,p**6)
    den = (u+(k-1)*slope) % slope_modulus
    num = (u*slope-(k-1)) % slope_modulus
    assert valuation(den,p) == valuation(num,p) == 4
    modulus = p**(precision-6)
    lam = (num//p**4) * pow(den//p**4,-1,modulus) % modulus
    iroot = u % logarithm_modulus
    while (iroot*iroot+1) % logarithm_modulus:
        iroot = (iroot-pow(iroot,-1,logarithm_modulus)) * pow(2,-1,logarithm_modulus) % logarithm_modulus
    assert (iroot-u) % (p*p) == 0
    j = 7 if p == 5 else 8
    difference = (lam*pow(iroot,-1,modulus)-2) % modulus
    assert valuation(difference,p) == j
    zlog = principal_log(u*pow(iroot,-1,logarithm_modulus),p,precision)
    assert valuation(zlog,p) == 2
    reduced_denominator = 28 if p == 5 else 140
    assert difference//p**j % p == 3*pow(reduced_denominator,-1,p)*pow(zlog//p**2,4,p) % p

    # The first weighted direction at layer j+1 already fails as an actual lift.
    x = -2*iroot % (p**(j+1))
    r,t = mul((u,k-1),(x,1))
    boundary_modulus = p**(7+j)
    X,Y = fourth_powers(u,boundary_modulus)
    actual = pow(X,r,boundary_modulus)*pow(Y,t,boundary_modulus) % boundary_modulus
    assert valuation(actual-1,p) == 6+j

    # Verify a shortest vector with the full p-adic slope directly by exponentiation.
    index = p**(4+j)
    w = shortest(slope % index,index)
    actual = pow(X,w[0],p**(6+j))*pow(Y,w[1],p**(6+j)) % (p**(6+j))
    assert actual == 1
    pi = oriented(u,p)
    pi4 = mul(mul(pi,pi),mul(pi,pi))
    eta_s = divide((u,k-1),pi4)
    x,y = mul((eta_s[0],-eta_s[1]),divide(w,pi4))
    assert (x+2*iroot*y) % (p**j) == 0 and x*x+4*y*y >= p**j
    assert 4*s*s*norm(w) >= p**(4+j)
    if p>7 and s**3 <= 85**3*p*p:
        assert 170**6*norm(w)**3 >= p**32
    return j, norm(w), difference//p**j % p


if __name__ == '__main__':
    for b in (0,1,2,3,4,5,11):
        weighted_shells(13*29**b,1000)
    u = 13*29**483
    weighted_shells(u,100)
    weighted_483(u)
    local(u,5,10_625)
    for trace,p in ((7,5),(41,29),(117,37),(515,101),(1393,197),(4443,281),(4005,389)):
        local(trace,p)
    local(13*11_796_311,801_037,176_884_429_255_795_040_703_966_845_559_989_905)
    print('7,100 weighted shells, five oriented 483 divisors and nine exact p^8 lattice minima passed.')
    # This odd representative agrees with the actual sparse trace through every local digit used.
    exponent = 227+256*2299
    modulus = 137**18
    original_137 = 13*pow(29,exponent,modulus) % modulus
    if original_137 % 2 == 0:
        original_137 += modulus
    assert original_137 % 137**2 == 12_156
    for trace,p in ((u,5),(41,29),(117,37),(515,101),(original_137,137),(13*11_796_311,801_037)):
        j, squared, residue = deep_local(trace,p)
        print(f'p={p}, v_p(lambda/i-2)={j}, leading digit={residue}, least squared length at p^{6+j}={squared}')
