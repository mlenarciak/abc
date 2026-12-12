#!/usr/bin/env python3
"""Check local lifts and actual integer controls on both positive endpoint classes."""

from math import gcd, isqrt, prod

from benchmark_739_root_characters import U, digit_word, jacobi, legendre


CONTROLS = (
    (509, 83, 102350872819514782724, 86770961862756805769141217834777326601),
    (509, 417, 33272944649332485124, 51350903058899138071555573364263893001),
    (433, 98, 25781283627408399364, 7606423938959902709741854595729569801),
    (433, 243, 31730898303095388164, 14410036380636386874926936011956616201),
)


def trace_at_fixed_f(a, f, modulus):
    r = (f-1) * pow(a, -1, modulus) % modulus
    x, y, z, v = 1, 0, 0, 1
    for digit in (a, a*pow(f, 3, modulus), a*f, a*f*f):
        x, y, z, v = (digit*x+y) % modulus, x, (digit*z+v) % modulus, z
    return ((a*pow(f,4,modulus)+r)*(x*x+y*y) + 2*(x*z+y*v)) % modulus


def lift_fixed_f(q, f, a, slope):
    modulus = q
    assert (trace_at_fixed_f(a, f, modulus)-2*U) % modulus == 0
    numerical = (trace_at_fixed_f(a+q,f,q*q) - trace_at_fixed_f(a,f,q*q)) // q
    assert slope == numerical % q != 0
    for _ in range(8):
        larger = q * modulus
        error = (trace_at_fixed_f(a,f,larger) - 2*U) // modulus
        a += modulus * (-error*pow(slope,-1,q) % q)
        modulus = larger
        assert (trace_at_fixed_f(a,f,modulus)-2*U) % modulus == 0


def local_data(w):
    d = 29*w*(13 if w == 433 else 1)
    if w == 509:
        data = ((5,4,1), (13,1,2), (29,1,2), (61,49,24), (509,83,321), (509,417,273))
    else:
        data = ((5,4,1), (13,1,2), (29,1,2), (61,11,20), (433,98,162), (433,243,79))
    for q, base, slope in data:
        s = 13 if q == 13 and w == 509 else 1
        lift_fixed_f(q, d*s*s, base, slope)
        if q in (5,61):
            assert legendre(d,q) == 1
        else:
            assert legendre(base*pow(4,-1,q),q) == 1
    # Dyadic construction: for A=4 the trace fixes an even R.  Then F/d is 1 mod 8.
    r, modulus = 0, 2
    for _ in range(13):
        candidates = [b for b in (r,r+modulus)
                      if (digit_word(4,b)[2]-2*U) % (2*modulus) == 0]
        assert len(candidates) == 1
        r, modulus = candidates[0], 2*modulus
    quotient = (1+4*r) * pow(d,-1,modulus) % modulus
    assert quotient % 8 == 1 and any(s*s % modulus == quotient for s in range(1,modulus,2))


def check_control(w, direction, a, s):
    d = 29*w*(13 if w == 433 else 1)
    f = d*s*s
    r, rem = divmod(f-1, a)
    assert rem == 0 and a%4 == r%2 == 0 and a > 0 and r > 0
    assert a%w == direction and a%13 == a%29 == 1
    assert s%29 and s%w and (s%13 == 0) == (w == 509)
    if w == 509:
        assert (s//13)%13
    ff, p, trace = digit_word(a, r)
    assert ff == f and gcd(p,f) == 1 and trace % 2 == 0
    t, u = (a*f**4+r)//2, trace//2
    m = t*t+f**4
    assert m*p*p == u*u+1
    assert (trace-2*U) % (256*prod(q*q for q in (5,13,29,61,w))) == 0
    assert u != U and p**4 >= u**3
    for q in (5,61):
        assert m%q == 0 and m%(q*q) and p%q and (t*f)%q
    for q in (13,29,w):
        assert f%q == 0 and (m*t*p)%q
        assert (m-t*t)%q == 0
        # Both specializations of the cofactor cyclic-quartic radicand are squares.
        assert {legendre(2*v*(u+p*v),q) for v in (t,-t)} == {1}
        assert legendre(p,q) == legendre(1+a*a,q)
    signs = [legendre(p,q) for q in (13,29,w)]
    assert signs == [-1,-1,1 if w==433 else -1]
    print(f"w={w}, A mod w={direction}, P bits={p.bit_length()}, fixed signs={signs}")


def small_ramification(limit):
    is_prime = bytearray(b'\x01') * (limit+1)
    is_prime[0:2] = b'\x00\x00'
    for q in range(2, isqrt(limit)+1):
        if is_prime[q]:
            is_prime[q*q::q] = b'\x00' * (1+(limit-q*q)//q)
    return [q for q in range(2,limit+1) if is_prime[q]
            and ((13*pow(29,739,q))**2+1) % q == 0]


def verify_ramified_characters():
    assert small_ramification(1_000_000) == [2,5,61]
    assert all((U*U+1) % q == 0 and (U*U+1) % (q*q) for q in (5,61))
    assert all((digit_word(a,r)[2] - a - r) % 16 == 0
               for a in range(0,16,2) for r in range(0,16,2))
    counts = {1: 0, -1: 0}
    for a in range(2,66,2):
        for r in range(-64,66,2):
            if not r:
                continue
            f,p,trace = digit_word(a,r)
            if trace % 16 != 2:
                continue
            t = (a*f**4+r)//2
            m = t*t+f**4
            q0 = 1+a*t
            sign = (-1)**(((f-1)//8) % 2)
            assert m*p*p == (trace//2)**2+1
            assert q0*q0-m*a*a == f and gcd(q0,m*p*f)==1
            assert jacobi(q0,m//2) == jacobi(q0,m*p*p//2) == jacobi(-2,q0) == sign
            assert jacobi(f,q0) == 1
            counts[sign] += 1
    assert all(counts.values())
    for w in (433,509):
        d = 29*w*(13 if w==433 else 1)
        for q,a,slope in ((5,4,1),(61,39,20)):
            assert legendre(d,q) == 1
            assert trace_at_fixed_f(a,1,q) == 2*U%q
            assert (trace_at_fixed_f(a+q,1,q*q)-trace_at_fixed_f(a,1,q*q))//q % q == slope
    print('Prime divisors of N through one million:', [2,5,61])
    print('Digit-word controls by fourth-power product:', counts)


if __name__ == '__main__':
    verify_ramified_characters()
    for prime in (433,509):
        local_data(prime)
    for entry in CONTROLS:
        check_control(*entry)
