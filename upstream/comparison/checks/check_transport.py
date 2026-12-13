"""Exact finite checks for the displacement estimate. Python 3 standard library.

The normal-form sample constructs the full translated monomial matrix on
the aperture and the lifted rows, then normalizes by an exact modular solve.
No floating-point values enter any comparison.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def generalized(n, k):
    return comb(n, k) if n >= 0 else (-1)**k * comb(k - n - 1, k)


def taylor_matrix(b, q):
    # Residue of Z^(q+i) in the monomial basis modulo (Z-1)^b.
    return [[sum(generalized(q + i, j) * comb(j, v) * (-1)**(j - v)
                 for j in range(v, b)) for v in range(b)] for i in range(b)]


def pivot_rank(matrix, p=None):
    a = [[Fraction(u) if p is None else u % p for u in row] for row in matrix]
    n = len(a)
    k = 0
    for j in range(len(a[0])):
        r = next((h for h in range(k, n) if a[h][j]), None)
        if r is None:
            continue
        a[k], a[r] = a[r], a[k]
        inv = 1 / a[k][j] if p is None else pow(a[k][j], -1, p)
        for h in range(k + 1, n):
            if a[h][j]:
                x = inv * a[h][j]
                for i in range(j, len(a[0])):
                    a[h][i] -= x * a[k][i]
                    if p is not None:
                        a[h][i] %= p
        k += 1
        if k == n:
            break
    return k


def check_powers():
    n = 0
    for q in range(1, 41):
        for b in range(1, q // 4 + 2):
            A, B = taylor_matrix(b, q), taylor_matrix(b, -q)
            for i, j in product(range(b), repeat=2):
                assert sum(A[i][k] * B[k][j] for k in range(b)) == int(i == j)
            assert max(sum(map(abs, row)) for row in A + B) <= 3**(q + b - 1)
            n += 1
    return n


def entry(v, j, L, c, p):
    if v <= L:
        return int(v == j)
    # [Z^j] Z^v modulo (Z-c)^(L+1), evaluated over F_p.
    return ((-1)**(L-j) * comb(v, j) * comb(v-j-1, L-j) * pow(c, v-j, p)) % p


def check_tails(extra):
    n = off = clipped = 0
    for p, s, q in [(2, 2, 13), (3, 3, 8), (2, 5, 12), (5, 3, 8), (7, 2, 20)]:
        P = p**(s-1)
        m = 3*s*q if extra else q
        for L in range(q * P // 4 + 1):
            b, r0 = divmod(L+1, P)
            for c in range(p):
                for i in range(L+1):
                    u, r = divmod(i, P)
                    size = b + int(r < r0)
                    clipped += int(0 < r0 < P and r >= r0)
                    for j in range(L+1):
                        v, t = divmod(j, P)
                        a = entry(i + m*P, j, L, c, p)
                        if t == r:
                            assert a == entry(m + u, v, size-1, c, p)
                        elif not (t < r0 <= r):
                            assert a == 0
                        elif a:
                            off += 1
                        n += 1
    assert off > 0 and clipped > 0
    return n


def check_normal(p, q, a0, b0, c0, extra):
    m = 6*q if extra else q
    # s=2.  Coordinates A, B, Z are base slots at roots 01, 12, 02.
    # W is the remaining slot at root 02, with order weight p and
    # Carnot weight 2p.  Aperture radius is floor(qp/4).
    D = q * p // 4
    zero = (0, 0, 0, 0)

    def scale(u, x):
        return {key: u*v % p for key, v in x.items() if u*v % p}

    def add(*xs):
        r = Counter()
        for x in xs:
            r.update(x)
        return scale(1, r)

    def mul(x, y):
        r = Counter()
        for i, v in x.items():
            for j, w in y.items():
                k = tuple(a+b for a, b in zip(i, j))
                if sum(k[:3]) + p*k[3] <= D:
                    r[k] += v*w
        return scale(1, r)

    one = {zero: 1}

    def power(x, n):
        y = one
        while n:
            if n & 1:
                y = mul(y, x)
            x = mul(x, x)
            n //= 2
        return y

    def carry(x, y):
        return add(*(scale(-(comb(p, j)//p), mul(power(x, j), power(y, p-j)))
                     for j in range(1, p)))

    def slot1(n):
        return (n - n**p)//p % p

    A, B, Z, W = ({tuple(int(j == i) for j in range(4)): 1} for i in range(4))
    a, b, c = (scale(u, one) for u in (a0, b0, c0))
    at, bt = add(a, A), add(b, B)
    zt = add(c, Z, scale(a0, B))
    raw = add(scale(slot1(c0), one), W, scale(slot1(a0), power(B, p)),
              carry(c, Z), carry(add(c, Z), scale(a0, B)))
    hidden = add(scale(slot1(b0), one), carry(b, B))
    wt = add(raw, scale(-1, mul(power(at, p), hidden)))
    polys = (at, bt, zt, wt)
    idx = [(i, j, z, w) for w in range(D//p + 1) for i in range(D-p*w+1)
           for j in range(D-p*w-i+1) for z in range(D-p*w-i-j+1)]
    idx.sort(key=lambda t: t[0]+t[1]+2*t[2]+2*p*t[3])
    pos = {e: k for k, e in enumerate(idx)}
    powers = [[power(f, v) for v in range(D+1)] for f in polys]
    zextra = power(zt, m*p)
    low = []
    high = []
    for z in idx:
        a = one
        for r, h in enumerate(z):
            a = mul(a, powers[r][h])
        lo = {pos[i]: v for i, v in a.items()}
        hi = {pos[i]: v for i, v in mul(a, zextra).items()}
        assert max(lo) == len(low) and lo[len(low)] == 1
        low.append(lo)
        high.append(hi)

    # Solve U·low = high using unitriangularity in Carnot order.
    off = 0
    for e, h in zip(idx, high):
        coeff = {}
        for v in reversed(range(len(idx))):
            if (u := h.get(v, 0)):
                coeff[idx[v]] = u
                for j, a in low[v].items():
                    h[j] = (h.get(j, 0) - u*a) % p
        assert not any(h.values())
        i, j, z, w = e
        L = D - p*w - i - j
        for (i1, j1, _, w1) in coeff:
            assert w1 < w or (w1 == w and i1 <= i and j1 <= j)
            off += int((i1, j1, w1) != (i, j, w))
        for v in range(L+1):
            assert coeff.get((i, j, v, w), 0) == entry(z+m*p, v, L, c0, p)
    return len(idx), off


def check_cauchy():
    """Exact rank-one displacement with separated coordinates and high cost."""
    from math import lcm
    count = 0
    for n in (4, 6, 8, 10, 12):
        for m in (1, 6, 12):
            xs = list(range(1, n+1))
            ys = list(range(3*n, 4*n))
            den = [[v**m-u**m for u in xs] for v in ys]
            scale = lcm(*(x for row in den for x in row))
            R = [[scale//x for x in row] for row in den]
            assert pivot_rank(R) == n
            defect = [[R[i][j]*den[i][j] for j in range(n)] for i in range(n)]
            assert pivot_rank(defect) == 1
            keep = n//2
            assert pivot_rank(R[:keep]) == keep
            assert pivot_rank(defect[:keep]) == 1
            # A stronger comparison than the general bound for this sample.
            assert 3**(m*n) <= max(map(sum, R))**8
            count += 1
    assert Fraction(32, 9*96000) == Fraction(1, 27000)
    assert Fraction(128*2*2, 9*96000) == Fraction(16, 27000)
    return count



def check_rank():
    n = 0
    for q in (4, 8, 12):
        for b in range(1, q//4+2):
            div = taylor_matrix(b, q)
            for xs, ys in [([1, 2, 3], [3, 2, 1]), ([1, 3, 8], [5, 7, 12])]:
                R = [[1, 3, 2], [4, 1, 3], [1, 2, 1]]
                assert pivot_rank(R) == 3
                block = [[R[i][j]*div[u][v]*(xs[j]**(q+u-v)-ys[i]**(q+u-v))
                          for j, v in product(range(3), range(b))]
                         for i, u in product(range(3), range(b))]
                rank = pivot_rank(block)
                assert pivot_rank(block, 1000000007) == rank
                n += 1
    return n


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    print('Taylor matrix inverse and row bounds', check_powers())
    print('Frobenius blocks at shifts qP and 3sqP', [check_tails(t) for t in (False, True)])
    print('Characteristic-zero and finite-field ranks', check_rank())
    cases = [(2, 8, 3, 1, 3), (3, 8, 4, 2, 5), (3, 9, -1, 5, -2),
             (5, 5, 2, 7, 3), (5, 8, 1, 2, 7)]
    for extra in (False, True):
        data = [check_normal(*case, extra) for case in cases]
        assert sum(off for _, off in data) > 0
        print('Witt normal-form apertures and off-block counts', '3sqP' if extra else 'qP', data)
    print('Separated rank-one displacement tests', check_cauchy())
    print('PASS')
