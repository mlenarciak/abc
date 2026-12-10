"""Check the degree, height, 2-adic and finite-field certificates for trace 483.

Only Python's standard library is needed. The compressed file holds integer
coefficients. The verification does not call the lattice reduction that found them.
"""

import json
import lzma
from fractions import Fraction
from functools import cache
from math import isqrt
from pathlib import Path


if not __debug__:
    raise RuntimeError('The certificate verifier requires Python assertions to be enabled.')


TRACE = 26 * 29**483
LOWER = 135_270_438
UPPER = 13 * 10**22
# Uniform for either sign of R, by the relative-error bound 16 / LOWER**2.
HEIGHT = (TRACE*LOWER**2 + LOWER**2-17) // (LOWER**2-16)
DISK = 256
CERTIFICATES = Path(__file__).with_name('data') / 'period_nine_trace_483.json.xz'


def trace_by_matrices(a, r, modulus):
    f = (1 + a*r) % modulus
    x, y, z, w = 1, 0, 0, 1
    for digit in (a, a*f**3, a*f, a*f**2):
        x, y, z, w = (x*digit+y) % modulus, x, (z*digit+w) % modulus, z
    return ((a*f**4+r)*(x*x+y*y) + 2*(x*z+y*w)) % modulus


def trace_and_derivative(a, r, mask):
    """The trace R + A G(A,1+AR) and its R derivative, modulo mask+1."""
    f = (1 + a*r) & mask
    h = (a*a*f**4) & mask
    dh = (4*a**3*f**3) & mask
    value, diff = 1, 0
    for term, derivative in (
        (5*f+4, 5), (10*f**2+11*f+6, 20*f+11),
        (10*f**3+9*f**2+7*f+4, 30*f**2+18*f+7),
        (5*f**4+f**3+f**2+f+1, 20*f**3+3*f**2+2*f+1),
    ):
        diff = (diff*h + value*dh + a*derivative) & mask
        value = (value*h + term) & mask
    return (r+a*value) & mask, (1+a*diff) & mask


def lift_coordinate(a, bits, target=TRACE):
    """Find the unique R modulo 2**bits at this even A by Newton doubling."""
    r, precision = 0, 1
    while precision < bits:
        precision = min(2*precision, bits)
        mod = 1 << precision
        value, derivative = trace_and_derivative(a, r, mod-1)
        r = (r - (value-target)*pow(derivative, -1, mod)) % mod
    return r


@cache
def weight(i, j):
    # A^(16i) R^(16j) <= HEIGHT^j |A|^(16i-25j).
    e = 16*i - 25*j
    bound = HEIGHT**j * UPPER**max(e, 0) // LOWER**max(-e, 0)
    root = isqrt(isqrt(isqrt(isqrt(bound))))
    return root + 1


def evaluate(poly, a, r, modulus):
    max_i = max(i for i, _, _ in poly)
    max_j = max(j for _, j, _ in poly)
    ap, rp = [1], [1]
    for _ in range(max_i):
        ap.append(ap[-1]*a % modulus)
    for _ in range(max_j):
        rp.append(rp[-1]*r % modulus)
    return sum(c * ((ap[i]*rp[j]) % modulus) for i, j, c in poly) % modulus


def is_prime(q):
    return q >= 2 and all(q % i for i in range(2, isqrt(q)+1))


def check_small_coordinates():
    """Independently check the lower endpoint at this index in both projections."""
    masks = [[], [], [], []]
    for q in range(3, 314, 2):
        if not is_prime(q):
            continue
        images = [bytearray(q), bytearray(q)]
        for a in range(q):
            for r in range(q):
                if trace_by_matrices(a, r, q) == TRACE % q:
                    images[0][a] = images[1][r] = 1
        for index, image in enumerate(images):
            for k, sign in enumerate((1, -1)):
                good = bytes(image[(sign*2*n) % q] for n in range(q))
                masks[2*index+k].append((q, good))

    for column in masks:
        column.sort(key=lambda pair: Fraction(sum(pair[1]), pair[0]))
        first = [(q, [n for n in range(q) if not good[n]]) for q, good in column[:14]]
        for start in range(1, LOWER//2+1, 1_000_000):
            size = min(1_000_000, LOWER//2+1-start)
            alive = bytearray(b'\x01')*size
            for q, forbidden in first:
                for residue in forbidden:
                    offset = (residue-start) % q
                    alive[offset::q] = bytes((size+q-1-offset)//q)
            pos = alive.find(1)
            while pos >= 0:
                n = start+pos
                assert any(not good[n % q] for q, good in column[14:]), 2*n
                pos = alive.find(1, pos+1)


def check_disk(row):
    a0, bits, q, polys = row
    assert 0 <= a0 < DISK and a0 % 2 == 0 and bits > 0 and is_prime(q) and polys
    modulus = 1 << bits
    for poly in polys:
        assert poly and all(i >= 0 and j >= 0 and c != 0 for i, j, c in poly)
        assert sum(abs(c)*weight(i, j) for i, j, c in poly) < modulus
    # (256 Z)^k vanishes modulo 2^bits. k ordinary integer samples suffice.
    for z in range((bits+7)//8):
        a = a0 + DISK*z
        r = lift_coordinate(a, bits)
        assert trace_by_matrices(a, r, modulus) == TRACE % modulus
        assert all(evaluate(poly, a, r, modulus) == 0 for poly in polys)
    for a in range(q):
        for r in range(q):
            if trace_by_matrices(a, r, q) == TRACE % q:
                assert any(evaluate(poly, a, r, q) for poly in polys)


def main():
    check_small_coordinates()
    print(f'At b=483 the two signed projections exclude all nonzero magnitudes through {LOWER:,}.')
    assert {(a, r) for a in range(4) for r in range(4)
            if trace_by_matrices(a, r, 4) == TRACE % 4} == {(0, 2), (2, 0)}
    assert all(trace_by_matrices(a, 0, 7) != TRACE % 7 for a in range(7))
    assert HEIGHT*(LOWER**2-16) >= TRACE*LOWER**2
    assert HEIGHT < UPPER**25 * LOWER**16
    for a, r, bits in ((2, 4, 33), (6, 12, 131), (252, 86, 257)):
        modulus = 1 << bits
        target = trace_by_matrices(a, r, modulus)
        assert lift_coordinate(a, bits, target) == r
    with lzma.open(CERTIFICATES, 'rt', encoding='ascii') as handle:
        rows = json.load(handle)
    assert sorted(row[0] for row in rows) == list(range(0, DISK, 2))
    for row in rows:
        check_disk(row)
    print(f'All {len(rows)} even A classes modulo {DISK} are excluded for nonzero A and R.')
    print('The only integral point is (0, 26*29^483).')
    print(f'{sum(len(row[3]) for row in rows)} auxiliary polynomials and '
          f'{sum((row[1]+7)//8 for row in rows)} exact 2-adic samples.')
    print(f'The finite-field witness primes are {sorted({row[2] for row in rows})}.')


if __name__ == '__main__':
    main()
