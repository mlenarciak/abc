#!/usr/bin/env python3
"""Verify the integral Taylor coefficients and archimedean constants."""
import json
from fractions import Fraction
from pathlib import Path


def zero_chart(degree):
    """Return integer power-series operations modulo s^(degree+1)."""
    one = [1] + [0] * degree
    s = [0, 1] + [0] * (degree - 1)

    def add(a, b):
        return [x + y for x, y in zip(a, b)]

    def scale(a, k):
        return [k * x for x in a]

    def mul(a, b):
        out = [0] * (degree + 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b[:degree + 1-i]):
                    if y:
                        out[i+j] += x*y
        return out

    def power(a, n):
        result = one
        while n:
            if n % 2:
                result = mul(result, a)
            a = mul(a, a)
            n //= 2
        return result

    def inverse(a):
        assert a[0] == 1
        out = [1]
        for k in range(1, degree+1):
            out.append(-sum(a[j]*out[k-j] for j in range(1, k+1)))
        return out

    l, b, j = one.copy(), one.copy(), [0] * (degree + 1)
    l[2], l[4] = 6, 1
    b[2], b[4] = 10, 5
    # Exact value of ((1-s^2)*l^2-b^2)/s.
    j[1], j[3], j[5], j[7], j[9] = -9, -84, -126, -36, -1
    assert mul(s, j) == add(mul(add(one, scale(power(s, 2), -1)), power(l, 2)),
                            scale(power(b, 2), -1))
    a = mul(s, mul(power(b, 3), inverse(power(l, 4))))
    r = mul(j, mul(power(l, 4), inverse(power(b, 5))))
    assert a[1] == 1 and r[1] == -9

    # An independent check that the expansion actually solves the four digits.
    f = add(one, mul(a, r))
    x, y, z, w = one, [0] * (degree+1), [0] * (degree+1), one
    for digit in [a, mul(a, power(f, 3)), mul(a, f), mul(a, power(f, 2))]:
        x, y, z, w = add(mul(x, digit), y), x, add(mul(z, digit), w), z
    p = add(power(x, 2), power(y, 2))
    d = add(mul(x, z), mul(y, w))
    assert not any(add(mul(add(mul(a, power(f, 4)), r), p), scale(d, 2)))
    assert a == mul(s, add(p, scale(mul(a, d), -1)))
    return a, r, mul, power, scale, add


def check_order(chart, coefficients, degree):
    a, r, mul, power, scale, add = chart
    summed = scale(a, 0)
    a_powers = {i: power(a, i) for i in {ij[0] for ij in coefficients}}
    r_powers = {j: power(r, j) for j in {ij[1] for ij in coefficients}}
    for (i, j), c in coefficients.items():
        summed = add(summed, scale(mul(a_powers[i], r_powers[j]), c))
    assert not any(summed[:degree]) and summed[degree] % 29 != 0
    return summed[degree] % 29


def bound_constant(coefficient_norm, height_exponent):
    m, n = height_exponent.numerator, height_exponent.denominator
    upper = 52**m * coefficient_norm**n
    k = 0
    while 29**(k+1) <= upper:
        k += 1
    assert 29**k <= upper < 29**(k+1)
    return k


def main():
    path = Path(__file__).with_name("data") / "period_nine_axis_16_10.txt"
    header_line, vector_line = path.read_text().splitlines()
    u, v, degree, norm = json.loads(header_line)
    vector = json.loads(vector_line)
    assert (u, v, degree) == (16, 10, 135)
    exponents = [(i, j) for i in range(u+1) for j in range(v+1) if (i+j) % 2]
    coefficients = dict(zip(exponents, vector, strict=True))
    c = coefficients[0, 1]
    assert c % 2 == 1 and coefficients[1, 0] == 9*c
    for a in (0, 2):
        for r in (0, 2):
            f = 1+a*r
            x, y, z, w = 1, 0, 0, 1
            for digit in (a, a*f**3, a*f, a*f**2):
                x, y, z, w = (x*digit+y) % 4, x, (z*digit+w) % 4, z
            trace = (a*f**4+r)*(x*x+y*y) + 2*(x*z+y*w)
            assert trace % 4 == (9*a+r) % 4
            assert sum(h*a**i*r**j for (i,j),h in coefficients.items()) % 4 == c*trace % 4
    assert sum(map(abs, vector)) == norm
    residue = check_order(zero_chart(degree), coefficients, degree)
    assert residue == 5
    left, right, constant = 25*degree, 16, bound_constant(norm, Fraction(16, 25))
    assert (left, right, constant) == (3375, 16, 1048)
    assert constant+1 < (25-right)*227
    print(f"{len(vector)} terms, bidegree {(u,v)}, order {degree}, "
          f"leading coefficient {residue} modulo 29. Linear part {c}*(9A+R).")
    print(f"{left}e <= {right}b+{constant}. At b=739: e <= {(right*739+constant)//left}.")


if __name__ == "__main__":
    main()
