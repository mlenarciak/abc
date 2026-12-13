"""Verify a 29-adic obstruction to 29^e dividing F in the period-nine trace at 739."""

import json
import lzma
from math import isqrt
from pathlib import Path


TRACE = 26 * 29**739


def root(value, n):
    if n == 16:
        for _ in range(4):
            value = isqrt(value)
        return value
    lo = 1 << ((value.bit_length()-1)//n)
    hi = 2*lo
    while hi-lo > 1:
        middle = (hi+lo)//2
        if middle**n <= value:
            lo = middle
        else:
            hi = middle
    return lo


def parity_check():
    pairs = []
    for a in range(4):
        for r in range(4):
            f = 1+a*r
            x,y,z,h = 1,0,0,1
            for digit in (a,a*f**3,a*f,a*f**2):
                x,y,z,h = (digit*x+y)%4,x,(digit*z+h)%4,z
            trace = (a*f**4+r)*(x*x+y*y) + 2*(x*z+y*h)
            if trace % 4 == TRACE % 4:
                pairs.append((a,r))
    assert TRACE % 4 == (-TRACE) % 4 == 2 and pairs == [(0,2),(2,0)]


def chart(x, modulus):
    # True trace ±26*29^739 vanishes modulo every certificate modulus.
    l = (1+6*x**2+x**4) % modulus
    b = (1+10*x**2+5*x**4) % modulus
    j = -x*(x*x+3)*(x**6+33*x**4+27*x*x+3)
    a = x*pow(b,3,modulus)*pow(l,-4,modulus) % modulus
    r = j*pow(l,4,modulus)*pow(b,-5,modulus) % modulus
    # Check the chart directly against the four digit matrices at every sample.
    f = (1+a*r) % modulus
    u, v, w, z = 1, 0, 0, 1
    for e in (0, 3, 1, 2):
        digit = a*pow(f, e, modulus) % modulus
        u, v, w, z = (u*digit+v) % modulus, u, (w*digit+z) % modulus, w
    p = (u*u+v*v) % modulus
    off = (u*w+v*z) % modulus
    assert ((a*pow(f, 4, modulus)+r)*p+2*off) % modulus == 0
    assert (x*(p-a*off)-a) % modulus == 0
    return (a-1) % modulus, (r+1) % modulus


def verify_band(e, band):
    lo, hi, v, poly = band
    assert 1 <= e <= v <= 739 and 4*e <= 739
    g, mod = 29**e, 29**v
    height = 2*TRACE-1
    assert (g-1)*(g**4-1)>32
    assert all(i >= 0 and j >= 0 for i,j,c in poly)
    assert sum(c for i,j,c in poly) % 2 == 1
    bound = 0
    for i,j,c in poly:
        s = 16*i-25*j
        upper16 = height**j * hi**max(s,0) // lo**max(-s,0)
        bound += abs(c)*2**(i+j)*(1+root(upper16,16))
    assert bound < mod
    h = (v+e-1)//e
    for z in range(h):
        x,y = chart(1+g*z,mod)
        xp = [1]
        yp = [1]
        for _ in range(max(i for i,j,c in poly)):
            xp.append(xp[-1]*x % mod)
        for _ in range(max(j for i,j,c in poly)):
            yp.append(yp[-1]*y % mod)
        assert sum(c*xp[i]*yp[j] for i,j,c in poly) % mod == 0
    print(f'{len(poly)} terms, total degree '
          f'{max(i+j for i,j,c in poly)}, {h} rational-chart samples mod 29^{v}, '
          f'height bound {mod.bit_length()-bound.bit_length()} bits below the modulus.')
    return lo, hi


if __name__ == '__main__':
    path = Path(__file__).with_name('data') / 'period_nine_base_739.json.xz'
    data = json.loads(lzma.decompress(path.read_bytes()))
    parity_check()
    e = data['exponent']
    assert e == 2
    g = 29**e
    min_a = g-1
    max_a = root((2*TRACE-1)//(g**4-1)**16,25)
    upper = min_a-1
    for band in sorted(data['bands'], key=lambda band: band[0]):
        lo, hi = verify_band(e,band)
        assert min_a <= lo <= upper+1 and lo <= hi <= max_a
        upper = max(upper,hi)
    assert upper == max_a
    print(f'All signed integral trace rows at b=739 satisfy 29^{e} ∤ F.')
