"""Integer recurrence checks and finite analytic elimination for Note 91.

The local computations use a truncated bivariate ring over F_1009. They
test the cancellation algorithm separately from the Pell identities.
"""
from fractions import Fraction
from itertools import product
from math import isqrt


def mul(x, y, m):
    r, s = x
    t, u = y
    return (r*t+m*s*u, r*u+s*t)


def check(U, p, q, t, n):
    m, rem = divmod(U*U+1, p*p)
    assert rem == 0
    d = q*q*m-t*t
    A, a = U, p
    for _ in range(n):
        A, a = mul((A, a), (t, -q), m)
    C = -a
    A, a = mul((A, a), (t, -q), m)
    E, D = q*A+a*t, q*A-a*t
    assert E == d*C and d and C and a
    assert C*D == a*a+q*q*(-d)**n
    assert A*A-m*a*a == -(-d)**(n+1)
    b = [1, C]
    L = 1
    for j in range(1, n+1):
        b.append(C*b[j]+q*q*(-d)**(n-j)*L)
        L = D*L+(-d)**j*b[j]
        assert d*b[j+1] == a*a*b[j-1]+(d*C-D)*b[j]
    z = a*t, a*q
    x = D+z[0], z[1]
    for j in range(1, n+2):
        x = mul(x, z, m)
        assert x == (d**j*(a*a*b[j-1]+b[j]*z[0]), d**j*b[j]*z[1])
    P = (-1)**(n+1)*(2*a*a*b[n]+(d*C-D)*b[n+1])
    assert P == 2*q*a**(n+1)*U
    assert (-1)**(n+1)*b[n+1] == a**n*p
    return a, C, D, d, P


def supported():
    tested = 0
    for b in (*range(1, 17), 227, 483, 739):
        U = 13*29**b
        for p in (1, 5, 17, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149):
            if (U*U+1) % (p*p):
                continue
            m = (U*U+1)//(p*p)
            for q, n, upper in product((1, 2, 3, 7), range(2, 10), (0, 1)):
                check(U, p, q, isqrt(m*q*q)+upper, n)
                tested += 1
    return tested


def constructed(a, d):
    # q=1, C=-1. Neither the construction nor the numerical identities
    # require the resulting U to have the benchmark prime support.
    D = -(a*a+d**4)
    t, rem = divmod(-d-D, 2*a)
    m = t*t+d
    assert rem == 0 and t > 0 and m > 0
    x = -d-a*t, a
    for _ in range(5):
        x = mul(x, (t, 1), m)
    den = (-d)**5
    assert x[0] % den == x[1] % den == 0
    U, p = x[0]//den, x[1]//den
    assert min(U, p) > 0
    assert check(U, p, 1, t, 4) == (a, -1, D, d, 2*a**5*U)
    base = 8*a*t-d
    assert 0 < base**4 < 4**4*2*a**5*U < (base+1)**4


P = 1009


def plus(*terms):
    out = {}
    for term in terms:
        for i, x in term.items():
            out[i] = (out.get(i, 0)+x) % P
    return {i: x for i, x in out.items() if x}


def scale(a, k, i=0, j=0):
    return {(r+i, s+j): x*k % P for (r, s), x in a.items()
            if r+i < Z and s+j < T and x*k % P}


def times(a, b):
    return plus(*(scale(b, k, i, j) for (i, j), k in a.items()))


def equations(n, c, v):
    # q=2, a=u_0=1, v_0=-1. The b and L values are weighted versions.
    one = {(0, 0): 1}
    f = plus(times(c, v), scale(one, -1, 0, 2*n), scale(one, -4*(-1)**n, n))
    t = plus(scale(c, 1, 1), scale(v, -1))
    b, L = c, one
    for j in range(1, n+1):
        prev = b
        b, L = (plus(times(c, b), scale(L, 4*(-1)**(n-j), n-j)),
                plus(times(v, L), scale(b, (-1)**j, j)))
    g = plus(scale(prev, 2, 0, 2*n), times(t, b), scale(one, -4*(-1)**(n+1)))
    return f, g


def series(n):
    c, v = {}, {(0, 0): P-1}
    # Coefficient by coefficient, using the constant Jacobian. We use g
    # multiplied by (-1)^(n+1), so its v derivative is (-1)^n 4n.
    inv = pow((-1)**n*4*n, -1, P)
    for degree in range(1, Z+T-1):
        f, g = equations(n, c, v)
        for (i, j), x in f.items():
            if i+j == degree:
                c[i, j] = x
        for (i, j), x in g.items():
            if i+j == degree:
                v[i, j] = (-x*inv) % P
    assert equations(n, c, v) == ({}, {})
    return c, v

def elimination(n, M):
    global Z, T
    Z, T = n*n*M+1, 4*n+3
    c, v = series(n)
    one = {(0, 0): 1}
    rows = []
    for i, j, l in product(range(n), range(n), range(M)):
        f = scale(one, 1, i)
        for _ in range(j):
            f = times(f, v)
        for _ in range(l):
            f = times(f, c)
        w = 2*i+(n+1)*j+(n-1)*l
        assert all((2*r+s-w) % (n+1) == 0 for r, s in f)
        rows.append((w, f))
    assert 2*sum(w for w, _ in rows) == n*n*M*(n-1)*(M+n+2)
    shifts = 0
    for degree in range(len(rows)):
        def val(row):
            return min((s for r, s in row[1] if r == degree), default=T)
        m = min(range(degree, len(rows)), key=lambda j: val(rows[j]))
        rows[degree], rows[m] = rows[m], rows[degree]
        weight, pivot = rows[degree]
        assert all(r >= degree for r, _ in pivot)
        j = val(rows[degree])
        if j == T:
            continue
        inv = pow(pivot[degree, j], -1, P)
        for i in range(degree+1, len(rows)):
            w, f = rows[i]
            for s in range(j, T):
                x = f.get((degree, s), 0)
                if x:
                    assert (w-weight-(s-j)) % (n+1) == 0
                    shifts += 1
                    f = plus(f, scale(pivot, -inv*x, 0, s-j))
            assert all(r > degree for r, _ in f)
            rows[i] = w, f
    return shifts


def main():
    print(f"Signed integral recurrences: {supported()}.")
    for a, d in ((2, 51769), (6, -9359)):
        constructed(a, d)
    for j in range(20, 501):
        for d in (4*j+1, 1-4*j):
            constructed(2, d)
    print("Constructed signed controls: 964.")
    for n in range(2, 41):
        rho = Fraction(2*n*n-n+1, n**3*(n+1))
        gamma = Fraction(2, n+1)-n*rho
        assert gamma == Fraction(n-1, n*n*(n+1))
        assert Fraction(3, 2*n*(n+1)) < rho < Fraction(2, n*(n+1))
        for M in (1, 2, 7, 1000):
            cutoff = Fraction((n-1)*(M+n+2), (n+1)*(n*n*M-1))
            assert cutoff > gamma
    print("Boundary exponents checked through n=40.")
    for n in (2, 3, 4, 5):
        count = elimination(n, 2)
        assert count
        print(f"F_{P} local elimination at n={n}: z^{Z}, tau^{T}, {count} integral shifts.")


if __name__ == "__main__":
    main()
