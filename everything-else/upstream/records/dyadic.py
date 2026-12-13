"""Exact checks for the dyadic bound on the optimal abc exponent."""

from fractions import Fraction
from math import gcd

if not __debug__:
    raise RuntimeError("Run without -O")

A = 2543**4 * 182587 * 2802983 * 85813163
B = 2**15 * 3**77 * 11 * 173
C = 5**56 * 245983
R = 2543 * 182587 * 2802983 * 85813163 * 2 * 3 * 11 * 173 * 5 * 245983
L = 148
M = 108780000000
assert A + B == C and gcd(A, B) == 1 and B % 2 == 0
assert R**77 % (A*B*C) == 0
assert 2*M*R < B and C < 2**L
assert C**3 > R**4 and C**4 > 1024**4 * R**5
assert L * 735000000 == M
print("Bonse seed and rational cutoffs checked")

# Direct lifting, including c^t - a^t = b t h and the new radical bound.
# No factorization of c^t-a^t is necessary. A numerical upper bound is R*h.
for n in range(10):
    t = 2**n
    At, Ct = A**t, C**t
    Bt = Ct - At
    h, rem = divmod(Bt, B*t)
    assert h > 0 and not rem
    assert gcd(At, Bt) == 1
    assert B*t*R*h < R*Ct
    assert M*2*t*R*h < Ct
    assert Ct < 2**(L*t)
print("Ten lifted triples checked through exponent 512")

# Tests of the exact dyadic selection, on and next to powers of two.
points = set(range(1, 1201)) | {10**k for k in range(1, 1001)}
for j in range(2049):
    points.update({M*2**j + i for i in (-1, 0, 1)})
for m in points:
    x = Fraction(max(m,M), M)
    t = 1 << ((x.numerator-1)//x.denominator).bit_length()
    assert x <= t < 2*x and t & (t-1) == 0
    z = t/x
    assert 1 <= z < 2 and Fraction(B*t,R*max(m,M)) >= 2*z
    assert Fraction(735000000,max(m,M))*L*t == z
print(len(points), "choices of multiplier checked")
# The 38-minimum direct bound and the later filiform bound in Section 2.
def direct(u):
    x = (1440000+1235716*u) / (346573*u)
    return max(38, -(-x.numerator // x.denominator))


def filiform(u):
    d = 1 + 1/u
    # For these two arguments d is smaller than 2^11.
    assert 1 <= d < 2**11
    # Bound log d by reducing to an interval with ratio at most 2.
    b = 0
    while d >= 2**(b+1):
        b += 1

    def ln(x):
        z = (x-1)/(x+1)
        n = 18
        y = sum(2*z**k/k for k in range(1,2*n,2))
        return y, y+2*z**(2*n+1)/((2*n+1)*(1-z*z))

    values = []
    for a, l2 in zip(ln(d/2**b), ln(Fraction(2))):
        x = (1034124*d + 259686*(a+b*l2) + 1902500) / 1000000
        values.append(max(13, -(-x.numerator // x.denominator)))
    assert values[0] == values[1]
    return values[0]


u = Fraction(735000000,10**12)
assert u == Fraction(147,200000)
assert direct(Fraction(1,10**13)) == 41549687944535
assert direct(u) == 5657 and filiform(u) == 1412
assert direct(Fraction(1,3)) == 38 and filiform(Fraction(1,3)) == 13
print("Direct and filiform indices checked by rational enclosure")
