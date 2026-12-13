"""Independent exact checks for the palindromic word and its rational trace fibers."""

from fractions import Fraction
from itertools import product
from math import gcd


IDENTITY = (1, 0, 0, 1)


def mul(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def word(k, a, r):
    f = 1 + a*r
    exponents = [j//2 if j % 2 == 0 else k-1-j//2 for j in range(k)]
    half = IDENTITY
    for e in exponents:
        half = mul(half, (a*f**e, 1, 1, 0))
    x, y, z, v = half
    p, d, _, c = mul(half, (x, z, y, v))
    return f, p, d, c, a*f**k+r


def appell(k, x, a, trace):
    values = [1, x]
    for _ in range(k):
        values.append((2*x+trace*a)*values[-1] - (x*x+trace*x*a-a*a)*values[-2])
    return values


def check_row(k, a, r):
    f, p, d, c, s = word(k, a, r)
    power = f**k
    trace = s*p+2*d
    assert p*c-d*d == 1 and c+s*d == power*p
    assert trace*trace+4 == (s*s+4*power)*p*p

    base = (f+a*a*power, a, a*power, 1)
    matrix = prefix = IDENTITY
    continuants = [1, 1]  # Positions 0 and 1 represent L_{-1} and L_0.
    for j in range(k):
        matrix = mul(matrix, base)
        prefix = mul(mul(prefix, (a*f**j, 1, 1, 0)), (a*f**(k-j-1), 1, 1, 0))
        continuants.append(prefix[0])
        assert mul(prefix, (f**(j+1), 0, 0, 1)) == matrix
    assert prefix == (p, d, d, c)
    x = p-a*d
    assert gcd(x, a) == 1
    assert x*x+trace*x*a-a*a == f*p*p
    b = appell(k, x, a, trace)
    for n in range(1, k+2):
        assert b[n] == p**(n-1)*continuants[k+1-n]

    if f:
        assert (r*(trace-r)+1 + k*(1+a*a)*power) % (f*power) == 0
        assert (r*r*(p-1)-1 - ((k-1)*a*a-(k+1))*power) % (f*power) == 0


def check_fiber(k, w, trace):
    b, c = appell(k, w, 1, trace)[-2:]
    if not b or not c:
        return False
    v = c/b
    a, p = v**(k-1)/b, v**k/b
    f = (w*w+trace*w-1)/(v*v)
    r = (f-1)/a
    actual_f, actual_p, d, _, s = word(k, a, r)
    assert (actual_f, actual_p, s*p+2*d, (p-a*d)/a) == (f, p, trace, w)
    return True


def trace_mod(k, a, r, modulus):
    f = (1+a*r) % modulus
    half = IDENTITY
    for j in range(k):
        e = j//2 if j % 2 == 0 else k-1-j//2
        digit = a*pow(f, e, modulus) % modulus
        x, y, z, v = half
        half = ((digit*x+y) % modulus, x, (digit*z+v) % modulus, z)
    x, y, z, v = half
    return ((a*pow(f, k, modulus)+r)*(x*x+y*y) + 2*(x*z+y*v)) % modulus


def check_local_counts():
    field_counts = lift_counts = 0
    for ell, k in product([3, 5, 7, 13, 29], range(1, 10)):
        counts = [0]*ell
        zeros = []
        for a, r in product(range(ell), repeat=2):
            value = trace_mod(k, a, r, ell)
            counts[value] += 1
            if value == 0:
                zeros.append((a, r))
        for t in range(ell):
            if (t*t+4) % ell:
                missing = sum(value % ell == 0 for w in range(ell)
                              for value in appell(k, w, 1, t)[-2:])
                assert counts[t] == ell+1-missing
                field_counts += 1
        roots = [gcd(j, ell-1) for j in (k, k+1)]
        expected = ell+1-sum(d for d in roots if ((ell-1)//2) % d == 0)
        assert len(zeros) == expected
        if ell in (13, 29) and k in (4, 5, 6):
            mod = ell**2
            lifted_counts = [0]*ell
            for a, r in zeros:
                for i, j in product(range(ell), repeat=2):
                    value = trace_mod(k, a+i*ell, r+j*ell, mod)
                    assert value % ell == 0
                    lifted_counts[value//ell] += 1
            assert lifted_counts == [ell*expected]*ell
            lift_counts += ell
    return field_counts, lift_counts


def check_shifted_leading_terms():
    controls = 0
    for k, ell in product(range(1, 13), [3, 5, 7, 13, 29]):
        mod = ell**(k+1)
        w = Fraction(1, 1+ell)
        b,c = appell(k,w,1,0)[-2:]
        v = c/b
        a = v**(k-1)/b
        f = (w*w-1)/(v*v)
        r = (f-1)/a
        def residue(z):
            return z.numerator*pow(z.denominator,-1,mod) % mod
        aa, rr = residue(a), residue(r)
        actual_f, p, d, _, s = word(k,aa,rr)
        assert actual_f % ell == 0 and actual_f % (ell*ell) != 0
        assert (s*p+2*d) % mod == 0
        assert (rr*rr-1-2*k*actual_f**k) % mod == 0
        assert (p-2+2*(k+1)*actual_f**k) % mod == 0
        controls += 1
    return controls


def coefficient_step(prev, cur, trace):
    out = [0]*(len(cur)+1)
    for i,c in enumerate(cur):
        out[i] += trace*c
        out[i+1] += 2*c
    for i,c in enumerate(prev):
        out[i] += c
        out[i+1] -= trace*c
        out[i+2] -= c
    return out


def resultant(a, b):
    # The fraction-free determinant of the Sylvester matrix, with high terms first.
    m, n = len(a)-1, len(b)-1
    rows = [[0]*i+a[::-1]+[0]*(n-1-i) for i in range(n)]
    rows += [[0]*i+b[::-1]+[0]*(m-1-i) for i in range(m)]
    size = m+n
    previous, sign = 1, 1
    for k in range(size-1):
        if rows[k][k] == 0:
            index = next((i for i in range(k+1, size) if rows[i][k]), None)
            if index is None:
                return 0
            rows[k], rows[index] = rows[index], rows[k]
            sign = -sign
        pivot = rows[k][k]
        for i in range(k+1, size):
            value = rows[i][k]
            for j in range(k+1, size):
                rows[i][j] = (pivot*rows[i][j]-value*rows[k][j])//previous
        previous = pivot
    return sign*rows[-1][-1]


def check_resultants():
    for n in range(1, 11):
        # B_n and B_{n+1} have coefficient degrees at most n-1 and n in T.
        # The Sylvester determinant has degree ≤(n+1)(n-1)+n*n < 2n².
        for t in range(2*n*n+1):
            prev, cur = [1], [0,1]
            for _ in range(n-1):
                prev, cur = cur, coefficient_step(prev, cur, t)
            nxt = coefficient_step(prev, cur, t)
            assert [i*c for i,c in enumerate(cur) if i] == [n*c for c in prev]
            assert resultant(cur, nxt) == (t*t+4)**(n*(n-1)//2)


if __name__ == '__main__':
    rows = 0
    for k, a, r in product(range(1, 19), range(-3, 4), range(-3, 4)):
        check_row(k, a, r)
        rows += 1
    count = sum(check_fiber(k, w, t) for k, w, t in product(
        range(1, 13), map(Fraction, ['0', '1', '-1', '2', '1/2', '-2/3']), range(-3, 4)))
    check_resultants()
    fields, lifts = check_local_counts()
    shifted = check_shifted_leading_terms()
    print(f'{rows} signed integer words (k=1..18), {count} rational parameters (k=1..12), '
          f'10 symbolic resultants and derivatives, {fields} finite-field counts and {lifts} '
          f'prime-square fiber counts and {shifted} shifted leading terms passed.')
