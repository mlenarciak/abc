#!/usr/bin/env python3
"""Binary cyclic ranks and the rational character bases. No floating point."""
from itertools import product


def rank(rows, p=1009):
    pivots = {}
    for row in rows:
        a = list(row)
        for i in range(len(a)):
            if a[i] % p == 0:
                continue
            if i not in pivots:
                b = pow(a[i], -1, p)
                pivots[i] = [(x * b) % p for x in a]
                break
            c = a[i] % p
            a = [(x - c*y) % p for x, y in zip(a, pivots[i])]
    return len(pivots)


def binary():
    checks = matrix_checks = 0
    for m in range(1, 11):
        b = 1 << m
        for a in range(1, b // 2 + 1):
            # Two complementary sets of bits. Product 1+...+Z^(b-1).
            support = [i for i in range(b) if i & (b-a) == i]
            other = [i for i in range(b) if i & (a-1) == i]
            assert sorted(i+j for i in support for j in other) == list(range(b))
            assert support[-1] == b-a and support[0] == 0
            checks += 1
            if m <= 7:
                w = [int(i in support) for i in range(b)]
                rows = [[w[(j-i) % b] for j in range(b)] for i in range(b)]
                assert rank(rows) == a
                matrix_checks += 1
    print("PASS binary divisors", checks, "cyclic ranks modulo 1009", matrix_checks)


def field(r, poly):
    t = 1 << r

    def mul(x, y):
        v = 0
        while y:
            if y & 1:
                v ^= x
            x <<= 1
            if x & t:
                x ^= poly
            y >>= 1
        return v

    def trace(x):
        y = 0
        for _ in range(r):
            y ^= x
            x = mul(x, x)
        assert y in (0, 1)
        return y

    assert all(len({mul(x, y) for y in range(t)}) == t for x in range(1, t))
    ch = [1-2*trace(x) for x in range(t)]
    points = list(product(range(t), repeat=2))
    h = [[ch[mul(i, x) ^ mul(j, y)] for x, y in points] for i, j in points]
    for c in range(t):
        # H^T diag(chi(c*x*y)) H depends only on the sum of column indices.
        d = [ch[mul(c, mul(x, y))] for x, y in points]
        val = [sum(a*b for a, b in zip(row, d)) for row in h]
        if c:
            assert set(map(abs, val)) == {t}
        else:
            assert val == [t*t]+[0]*(len(points)-1)
    print("PASS finite field", t, "Walsh coefficients", t**3)
    return h


def mul(a, b):
    return [[sum(x*y for x, y in zip(ra, cb)) for cb in zip(*b)] for ra in a]


def kron(a, b):
    return [[x*y for x in ra for y in rb] for ra in a for rb in b]


def example():
    # b=4,a=2,t=2. Each factor changes at most twice so t=2 suffices.
    h = field(1, 0b11)
    eye = [[2*int(i == j) for j in range(4)] for i in range(4)]
    v = h[:3] + [[-x for x in h[3]]]
    o = [kron(x, y) for x, y in [(eye, eye), (h, eye), (h, h), (v, h)]]
    q = 2**15 * 4**8
    sy = 16*q**3
    x = [[0]*64 for _ in range(64)]
    y = [[0]*64 for _ in range(64)]
    for i, j in product(range(4), repeat=2):
        c = mul(list(zip(*o[i])), o[j])
        nonzero = {abs(v) for row in c for v in row if v}
        assert nonzero == {16 // 2**min(abs(j-i), 2)}
        if (j-i) % 2:
            continue
        for u, v in product(range(16), repeat=2):
            l, r = 16*i+u, 16*j+v
            y[l][r] = c[u][v] * q**(3+j-i)
            if j >= i:
                assert y[l][r] % sy == 0
                x[l][r] = y[l][r] // sy
    assert rank(y) == 32 and rank(x) == 64
    err = max(abs(sy*v-w) for rx, ry in zip(x, y) for v, w in zip(rx, ry))
    assert err * (q*2)**2 == sy
    assert max(abs(v) for rx in x for v in rx)*4 == q**2
    print("PASS 64 by 64 trial, rank pair (64, 32) modulo 1009, both norms exact")


if __name__ == "__main__":
    binary()
    for r, poly in [(2, 0b111), (3, 0b1011), (4, 0b10011), (5, 0b100101)]:
        field(r, poly)
    example()
