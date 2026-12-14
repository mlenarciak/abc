#!/usr/bin/env python3
"""Check all degree boxes in a finite range by exact elimination over F_p.

Use J=-T and A=J_0^p. In each residue class the common J_0^r factors
out, leaving normalized weights 1,1,p. All inputs in a fixed class
then have basis A^a Y^b Z^d. This script uses no external packages.
"""
from functools import lru_cache
from math import comb


def weight(p, e):
    return e[0] + e[1] + p * e[2]


def axes(p):
    # Z = J+p J^2+p^2 J^3, truncated after slot 2.
    # The second carry enters when adding Y and A^2 in slot 1.
    last = {(0, 0, 1): 1, (3*p, 0, 0): 1}
    if p > 2:
        last[p, p, 0] = 2
    for j in range(1, p):
        last[2*(p-j), j, 0] = (-comb(p, j)//p) % p
    return ({(1, 0, 0): 1}, {(0, 1, 0): 1, (2, 0, 0): 1}, last)


def multiply(p, a, b):
    out = {}
    for (x, y, z), v in a.items():
        for (i, j, l), w in b.items():
            t = (x+i, y+j, z+l)
            out[t] = (out.get(t, 0) + v*w) % p
    return {t: v for t, v in out.items() if v}


def subtract(p, vector, scalar, other):
    for t, v in other.items():
        a = (vector.get(t, 0) - scalar*v) % p
        if a:
            vector[t] = a
        else:
            vector.pop(t, None)


def test(p, cap):
    substitution = axes(p)
    basis = {}
    any_term, pure_term = {}, {}
    boxes = 0

    @lru_cache(maxsize=None)
    def image(a, b, d):
        if a:
            return multiply(p, substitution[0], image(a-1, b, d))
        if b:
            return multiply(p, substitution[1], image(0, b-1, d))
        if d:
            return multiply(p, substitution[2], image(0, 0, d-1))
        return {(0, 0, 0): 1}

    def order(t):
        return weight(p, t), t

    for n in range(cap+1):
        for d in range(n//p+1):
            for b in range(n-p*d+1):
                e = (n-p*d-b, b, d)
                column = image(*e).copy()
                # Track only original monomials using the last coordinate.
                source = {e: 1} if d else {}
                while column:
                    lead = max(column, key=order)
                    if lead not in basis:
                        break
                    previous, previous_source = basis[lead]
                    scalar = (column[lead]*pow(previous[lead], -1, p)) % p
                    subtract(p, column, scalar, previous)
                    subtract(p, source, scalar, previous_source)
                if not column:
                    raise ArithmeticError(('singular substitution', p, e))
                basis[lead] = column, source
                m = weight(p, lead)
                for a, j, k in source:
                    any_term[k] = min(any_term.get(k, m), m)
                    if a == j == 0:
                        pure_term[k] = min(pure_term.get(k, m), m)
        # Distinct leading monomials imply that a degree cut is spanned
        # by exactly those reduced columns whose leading weight passes it.
        for k in range(1, n//p+1):
            bound = max(p*k, 4*p*k + min((p-1)//2, n%p) - n)
            actual = any_term[k], pure_term[k]
            if actual != (bound, bound):
                raise ArithmeticError((p, n, k, actual, bound))
            boxes += 1
    print(p, cap, len(basis), boxes)
    return boxes


def main():
    print('p normalized_cap columns tested_minima')
    total = sum(test(p, cap) for p, cap in ((2, 23), (3, 25), (5, 28), (7, 28), (11, 33)))
    print('PASS', total, 'minima, each with both unrestricted and pure top support')


if __name__ == '__main__':
    main()
