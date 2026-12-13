"""Independent finite controls for 1+2^m+3^n=y^2.
D. J. Leitner, JTNB 23 (2011), Theorem 3.1 treats m,n >= 0.
The finite box checks the displayed list. Lean proves completeness.
"""

from fractions import Fraction
from math import isqrt


def root(q):
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    if a * a == q.numerator and b * b == q.denominator:
        return Fraction(a, b)


def main():
    moduli = (9, 16, 5, 7, 13)
    residues = {p: {x * x % p for x in range(p)} for p in moduli}

    def ok(m, n, p):
        return (1 + pow(2, m, p) + pow(3, n, p)) % p in residues[p]

    period = 12
    for p in moduli:
        assert pow(2, 4 + period, p) == pow(2, 4, p)
        assert pow(3, 2 + period, p) == pow(3, 2, p)
    cells = {(m, n) for m in range(4, 4 + period) for n in range(2, 2 + period)}
    for p in moduli:
        cells = {(m, n) for m, n in cells if ok(m, n, p)}
        if p == 9:
            assert all(m % 6 == 3 for m, n in cells)
        if p == 16:
            assert all(n % 4 == 1 for m, n in cells)
        if p == 5:
            assert all(m % 12 == 9 for m, n in cells)
        if p == 7:
            assert all(n % 3 != 1 for m, n in cells)
        print(f"PASS modulus {p}, surviving cells {len(cells)}")
    assert not cells
    expected = {
        (1, 0): 2,
        (5, 1): 6,
        (3, 3): 6,
        (-2, 0): Fraction(3, 2),
        (-2, -2): Fraction(7, 6),
        (-4, -2): Fraction(13, 12),
        (-6, -4): Fraction(73, 72),
    }
    hits = {}
    for m in range(-128, 129):
        for n in range(-128, 129):
            q = 1 + Fraction(2) ** m + Fraction(3) ** n
            y = root(q)
            if y:
                hits[m, n] = y
    assert hits == expected
    print("PASS signed exponent box, 7 positive-root triples")


if __name__ == "__main__":
    main()
