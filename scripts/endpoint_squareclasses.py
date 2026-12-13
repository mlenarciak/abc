"""Finite checks for endpoint squareclasses and the mixed degree estimates."""
from fractions import Fraction
from math import gcd, isqrt
from itertools import count, islice

P = 11
B = (1, 4, 4, 4, -2, 4, 4, 4, 1)


def octic(u, v, modulus=None):
    if modulus:
        return sum(c * pow(u, i, modulus) * pow(v, 8-i, modulus)
                   for i, c in enumerate(B)) % modulus
    return sum(c * u**i * v**(8-i) for i, c in enumerate(B))


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def norm(u):
    return u[0]*u[0] + u[1]*u[1]


def shift(u, m, v):
    return (u[0] + m*v[0], u[1] + m*v[1])


def reduced(u, v):
    while True:
        if norm(u) > norm(v):
            u, v = v, u
        ip = u[0]*v[0] + u[1]*v[1]
        if 2*abs(ip) <= norm(u):
            return u, v
        v = shift(v, -round(Fraction(ip, norm(u))), u)


def next_level(u, v, root, modulus):
    # Intersect the current lattice with one further linear congruence.
    assert octic(root, 1, modulus) == 0
    du = (u[0]-root*u[1])//modulus % P
    dv = (v[0]-root*v[1])//modulus % P
    assert du or dv
    if not du:
        u, v, du, dv = v, u, dv, du
    new_u = (P*u[0], P*u[1])
    new_v = shift(v, -(dv * pow(du, -1, P) % P), u)
    return reduced(new_u, new_v)


def exact_coset_row(u, v, s2, next_root):
    # The next root plus s^2 ensures exact, not just lower, depth.
    seed = next_root + s2
    seed += (1-seed) * pow(11*s2, -1, 6) % 6 * (11*s2)
    assert seed % 6 == 1
    vec = (isqrt(1800**2*s2)-seed, isqrt(720**2*s2)-1)
    i = round(Fraction(det(vec,v), 66*det(u,v)))
    j = round(Fraction(det(u,vec), 66*det(u,v)))
    a, b = shift(shift((seed, 1), 66*i, u), 66*j, v)
    assert norm((a-seed-vec[0], b-1-vec[1])) < 105**2*s2
    assert a % 6 == b % 6 == 1 and gcd(a*b, 66) == 1
    g = gcd(a, b)
    a, b = a//g, b//g
    assert 2*b < a < 3*b and a*a < 2048**2*s2
    assert octic(a, b, 11*s2) in range(s2, 11*s2, s2)
    assert gcd(a*b,66) == 1
    assert (a-2*b) % P == 0
    return a, b


def selected_rows(upto):
    root, m = 2, 11
    u, v = (2,1), (1,-5)
    for level in range(1,upto+1):
        next_root = root + (-octic(root,1,11*m)//m * 4 % 11)*m
        if 4*norm(u) >= m:
            a,b = exact_coset_row(u,v,m,next_root)
            yield (level,a,b)
        u,v = next_level(u,v,next_root,m)
        root,m = next_root,11*m


def admissible_primes(rows):
    # Avoid all prime divisors of the marks. A prime divisor of a primitive
    # quartic is either 2 or 1 mod 8.
    marks = [a*b*(a*a-b*b) for _, a, b in rows]
    for q in count(101, 2):
        if q % 8 == 1 or any(q % j == 0 for j in range(3, isqrt(q)+1, 2)):
            continue
        if all(x % q for x in marks):
            yield q


def rank_certificate(rows):
    basis = {}
    fixed = [2, 3, 11, 13, 29]
    items = list(fixed)
    for _, a, b in rows:
        items.extend((a*b, b*(a-b), b*(a+b), a**4+b**4))
    probes = list(islice(admissible_primes(rows), len(items)+40))
    for value in items:
        w = 0
        for p in probes:
            sign = pow(value, (p-1)//2, p)
            assert sign == 1 or sign == p-1
            w = (w << 1) + int(sign == p-1)
        while w:
            pivot = w.bit_length()
            if pivot not in basis:
                basis[pivot] = w
                break
            w ^= basis[pivot]
    print(f"Levels {rows[0][0]} through {rows[-1][0]}, selected rows {len(rows)}.")
    print(f"Rank {len(basis)}/{len(items)} including {fixed}, using {len(probes)} primes through {probes[-1]}.")
    assert len(basis) == len(items)


def local_square_root(precision):
    # G(X)^2=(2+X)^4+1 as polynomials modulo X^(precision+1),
    # after normalizing by 17 and taking G(0)=1.
    coefficients = [Fraction(u,17) for u in (17,32,24,8,1)]
    series = [Fraction(1)]
    for k in range(1,precision+1):
        c = coefficients[k] if k <= 4 else 0
        series.append((c-sum(series[i]*series[k-i] for i in range(1,k)))/2)
    for i in range(precision+1):
        assert sum(series[j]*series[i-j] for j in range(i+1)) == (
            coefficients[i] if i <= 4 else 0)
    assert all(c.denominator%11 for c in series)
    for depth in (1,2,7):
        x = 11**depth
        value = sum(c*x**i for i,c in enumerate(series))
        residual = 17*value*value - (2+x)**4 - 1
        assert residual.numerator % 11**(depth*(precision+1)) == 0
    print('formal square-root series through degree', precision)


def scalar_weights():
    for m in range(1,101):
        for n in range(m,201):
            L1,L2 = round(Fraction(2*n,m)), 2
            assert L1 >= 2
            saving = 2*min((L1+1)*m,(L2+1)*n) - L1*m-L2*n
            assert 2*saving >= 3*m
    for k in range(1,33):
        for L in (16*k,16*k+1,19*k+1,100*k):
            d = L//(4*k)
            for kg in range(1,k+1):
                # Checking the worst included top degree suffices by monotonicity.
                size = L-2*kg-L//2+1
                assert 8*(size-d*kg) >= size
    print('two-row and matrix weight checks passed')


def control():
    # The third multiple has the same kernel at substantially lower
    # relative depth. This verifies why both depth hypotheses matter.
    a,b = 145,67
    x = a*(a**8-6*a**4*b**4-3*b**8)
    y = b*(3*a**8+6*a**4*b**4-b**8)
    g = gcd(x,y)
    assert g == 8
    x,y = x//g,y//g
    product = (a**4+b**4)*(x**4+y**4)
    assert isqrt(product)**2 == product
    assert (x-2*y)%11 != 0 and (x+y)%11**2 == 0
    print('same-kernel off-branch control', x,y)


if __name__ == '__main__':
    scalar_weights()
    local_square_root(32)
    control()
    rank_certificate(list(selected_rows(256)))
