#!/usr/bin/env python3
"""Check the integral example in dimension 576, using exact integers only."""
from fractions import Fraction


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return list(map(list, zip(*a)))


def scale(q, a):
    return [[q * x for x in row] for row in a]


def add(a, b):
    return [[x + y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def mul(a, b):
    columns = transpose(b)
    return [[sum(x * y for x, y in zip(r, c) if x and y) for c in columns]
            for r in a]


def check():
    k = 24
    n = k * k
    q = k**15 + 2*k
    zeta = Fraction(2560, 2751)
    assert 0 < zeta <= 1
    assert Fraction(16, 15) * (1 + 20 / zeta) == k - Fraction(1, 120)
    assert 160 / zeta == 172 - Fraction(1, 16)

    # Real Hadamard matrix of order 24 from quadratic residues modulo 23.
    eye = identity(k)
    roots = {i**2 % 23 for i in range(1, 23)}
    p = [[1]*k] + [[1] + [1 if (i - j) % 23 in roots else -1
                          for j in range(23)] for i in range(23)]
    assert mul(p, transpose(p)) == scale(k, eye)
    shifts = [eye[j:] + eye[:j] for j in range(k)]
    j0 = [row if i < 12 else [-x for x in row]
          for i, row in enumerate(shifts[12])]
    assert mul(j0, j0) == scale(-1, eye)

    # Forwards A and scaled inverses B = q A^{-1}.
    a = [scale(q, shifts[i]) for i in range(1, k) if i != 12]
    b = [shifts[-i] for i in range(1, k) if i != 12]
    a.append(scale(q//2, add(eye, j0)))
    b.append(add(eye, scale(-1, j0)))
    assert len(a) == len(b) == k - 1
    assert all(mul(u, v) == scale(q, eye) for u, v in zip(a, b))
    assert all(x % k == 0 for t in a for r in t for x in r)
    assert all(sum(abs(t[i][j]) for t in b) == 1
               for i in range(k) for j in range(k))
    c, ci = [eye], [eye]
    for u, v in zip(a, b):
        c.append(mul(c[-1], u))
        ci.append(mul(v, ci[-1]))
    assert all(mul(t, s) == scale(q**i, eye)
               for i, (t, s) in enumerate(zip(c, ci)))

    # C_i^{-1} C_j creates the full rank-k rational product Y0.
    # X0 consists of its upper blocks with identity on the diagonal.
    # For every coordinate within the blocks, conjugate its k x k
    # coefficient array by p. Check X and the error entrywise.
    denom = q**(k - 1)
    y0 = [[scale(q**(k-1-i), mul(ci[i], c[j])) for j in range(k)]
          for i in range(k)]
    assert all(y0[i][i] == scale(denom, eye) for i in range(k))
    m, e, seen = 0, 0, 0
    for u in range(k):
        for v in range(k):
            l = [[block[u][v] for block in row] for row in y0]
            x = [[z if i <= j else 0 for j, z in enumerate(row)]
                 for i, row in enumerate(l)]
            xc = mul(mul(p, x), transpose(p))
            yc = mul(mul(p, l), transpose(p))
            for xr, yr in zip(xc, yc):
                for xi, yi in zip(xr, yr):
                    assert xi % (k * denom) == 0
                    m = max(m, abs(xi) // (k * denom))
                    e = max(e, abs(xi - yi))
                    seen += 1
    assert seen == n*n
    m_bound = Fraction(q**23, 2*k) + Fraction(q**23, q-1)
    e_bound = Fraction(1, k*q) + Fraction(1, q*(q-1))
    assert m <= m_bound < Fraction(3, 5)*n**172
    assert Fraction(3, 5)**16 * n < 1 and m**16 < n**2751
    assert Fraction(e, k*denom) <= e_bound < Fraction(1, n**8)
    print("PASS n =", n, "entries =", seen, "rank =", k, "det(X) = 1")
    print("M =", m)
    print("error numerator over 24*Q^23 =", e)
    print("rank quotient minus limiting envelope =", Fraction(1, 120))


if __name__ == "__main__":
    check()
