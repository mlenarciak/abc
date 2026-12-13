"""Exact checks for the determinant bounds and the three-factor example.

Python 3.10+ standard library. Run without -O. All divisions in the integer
determinant routine are checked. Small rational ranks use Fraction.
"""
from fractions import Fraction
from itertools import product
from math import factorial, gcd, lcm, prod
from random import Random


def transpose(mat):
    return [list(z) for z in zip(*mat)]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def det(mat):
    """Integer Bareiss elimination."""
    a = [list(r) for r in mat]
    n = len(a)
    assert n and all(len(r) == n for r in a)
    sign, pivot = 1, 1
    for i in range(n - 1):
        p = next((k for k in range(i, n) if a[k][i]), None)
        if p is None:
            return 0
        if p != i:
            a[i], a[p] = a[p], a[i]
            sign *= -1
        for k in range(i + 1, n):
            for j in range(i + 1, n):
                x = a[i][i] * a[k][j] - a[k][i] * a[i][j]
                a[k][j], rem = divmod(x, pivot)
                assert rem == 0
            a[k][i] = 0
        pivot = a[i][i]
    return sign * a[-1][-1]


def independent(rows):
    """Return original row indices in a greedy basis."""
    basis, keep = {}, []
    for i, row in enumerate(rows):
        v = list(map(Fraction, row))
        for j, a in basis.items():
            if v[j]:
                v = [x - v[j]*y for x, y in zip(v, a)]
        p = next((k for k, x in enumerate(v) if x), None)
        if p is not None:
            keep.append(i)
            basis[p] = [x / v[p] for x in v]
    return keep


def rank(rows):
    return len(independent(rows))


def lincomb(a, b, sign=1):
    return [[x + sign*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def join(*blocks):
    return [sum(r, []) for r in zip(*blocks)]


def flat(a):
    return [x for r in a for x in r]


def size(a):
    return max(map(abs, flat(a)), default=1)


def panels(w, u, a, alternatives, vs):
    """Compute one common determinant in all local bases.

    The columns of w,u,a are independent. Each alternative equals
    a + u*vs[i] modulo the span of w. Array entries are integers.
    """
    s, k, t = len(w[0]), len(u[0]), len(a[0])
    h = len(alternatives)
    assert h and t and k
    total_rows = s + k + t
    top = independent(join(w, u, a))
    assert len(top) == total_rows
    for z, v in zip(alternatives, vs):
        rem = lincomb(lincomb(z, a, -1), mul(u, v), -1)
        assert rank(join(w, rem)) == s
        assert rank(z) == t
    codes = sum(vs, [])
    pivs = independent(codes)
    v = len(pivs)
    e = identity(h*k)
    fill = [j - t for j in independent(transpose(codes) + e) if j >= t]
    assert len(fill) == h*k - v
    wv = [[0]*s + codes[j] for j in pivs]
    bottom = [j-v for j in independent(wv + join(w, a)) if j >= v]
    assert len(bottom) == s+t-v
    power = (h+1)*t - v
    d = (h+1)*s + h*k + power
    offset = h*(s+t)
    assert d == offset+t+len(fill)+s

    def assemble(z):
        board = []
        for i, alt in enumerate(alternatives):
            gap = lincomb(alt, a, -1)
            for r in top:
                row = [0]*d
                off = i*(s+t)
                row[off:off+s+t] = w[r] + z[r]
                row[offset:offset+t] = gap[r]
                for j, b in enumerate(fill):
                    if b // k == i:
                        row[offset+t+j] = u[r][b % k]
                board.append(row)
        for r in bottom:
            board.append([0]*offset + z[r] + [0]*len(fill) + w[r])
        assert len(board) == d
        return board

    same = det(assemble(a))
    assert same
    small = abs(det([join(w, u, a)[r] for r in top]))
    assert small
    assert all(det(assemble(z)) == same for z in alternatives)
    c = lcm(*(gcd(*flat(z)) for z in [a] + alternatives))
    assert small % c**t == 0
    assert same % c**power == 0
    aw, big, m = size(w), max(map(size, [a] + alternatives)), size(a)
    assert size(u) <= 2*big
    assert small <= factorial(total_rows)*aw**s*(2*big)**k*m**t
    assert abs(same) <= factorial(d)*aw**((h+1)*s)*(2*big)**(h*k)*m**power
    return c, power, abs(same)


def sharp(h, length, q):
    """u_r=q^r. Compute all polynomial remainders with integer arithmetic."""
    assert q > h
    t = h*length
    poly = [1]
    for i in range(1, h+1):
        poly = [x-i*y for x, y in zip([0]*length + poly, poly + [0]*length)]
    pq = sum(x*q**j for j, x in enumerate(poly))
    assert pq == prod(q**length-i for i in range(1, h+1))
    rem = [q**j for j in range(t)]
    for j in range(t):
        rem.append(-sum(c*rem[j+k] for k, c in enumerate(poly[:-1])))
    u = [[q**r] for r in range(t+1)]
    a = [[rem[r+j] for j in range(t)] for r in range(t+1)]
    assert abs(det(join(u, a))) == pq**t
    assert gcd(*flat(a)) == 1
    vs = [[[-i**(j//length)*q**(j % length) for j in range(t)]]
          for i in range(1, h+1)]
    alts = [lincomb(a, mul(u, v)) for v in vs]
    assert rank(sum(vs, [])) == h
    assert [gcd(*flat(z)) for z in alts] == [q**length-i for i in range(1, h+1)]
    assert min(map(size, alts)) >= size(a)
    c, power, d = panels([[] for _ in u], u, a, alts, vs)
    assert power == (h+1)*t-h == h*(t+length-1)
    assert d == pq**power * prod(factorial(i) for i in range(1, h))
    return d // pq**power


def arbitrary(h, t, k, v, s, rng):
    """Test extra old columns and all possible intermediate row ranks."""
    assert 0 < v <= min(t, h*k)
    n = s+k+t
    m = identity(n)
    for _ in range(3*n):
        i, j = rng.sample(range(n), 2)
        m[i] = [x + 2*y for x, y in zip(m[i], m[j])]
    w = [[6*x for x in row[:s]] for row in m]
    u = [row[s:s+k] for row in m]
    a = [row[s+k:] for row in m]
    vr = [e[:v] for e in identity(v)]
    basis = [r + [rng.randrange(4) for _ in range(t-v)] for r in vr]
    vs = [rng.choice(basis) for _ in range(h*k)]
    vs[:v] = basis
    rng.shuffle(vs)
    blocks = [vs[i*k:i*k+k] for i in range(h)]
    alts = []
    for z in blocks:
        extra = [[rng.randrange(4) for j in range(t)] for i in range(s)]
        mod_w = mul([[x//2 for x in row] for row in w], extra)
        alts.append(lincomb(lincomb(a, mul(u, z)), mod_w))
    _, power, _ = panels(w, u, a, alts, blocks)
    assert power == (h+1)*t-v


def overlapping():
    """Contributors share primes. Every modulus uses a cheap representative.

    Here C = g*a*b, P = g*(b-a). If W = e_1 the first determinant
    is exactly C*P, and the block determinant exactly (C*P)^h.
    For W = 2*e_1 a coefficient with denominator two is allowed.
    """
    assert abs(det([[1, 6, 0], [0, 12, 0], [0, 4, 2]])) == 24
    count = 0
    for g, a, b in [(2, 1, 3), (3, 2, 5), (10, 3, 7), (15, 2, 11)]:
        c, p = g*a*b, g*(b-a)
        moduli = [gcd(2**9, p), gcd(3**9, p), gcd(5**9, p)]
        assert gcd(a, b) == 1 and gcd(c, p) > 1 and lcm(*moduli) == p
        for ell, h, k in product([1, 2], range(1, 5), range(1, 4)):
            z = [[0]*k for _ in range(k)]
            def scale(s):
                return [[s*x for x in row] for row in identity(k)]
            w = scale(ell) + z + z
            a0 = z + z + scale(g*a)
            a1 = scale(g*b) + scale(b*p) + scale(g*b)
            u = lincomb(a1, a0, -1)
            for m in moduli:
                old = scale(g*b) + z + z
                assert rank(join(w, old)) == k
                assert all(x % m == 0 for x in flat(lincomb(u, old, -1)))
            assert abs(det(join(w, u, a0))) == (ell*c*p)**k
            content, power, volume = panels(w, u, a0, [a1]*h, [identity(k)]*h)
            assert content == c and power == h*k
            assert volume == (c*p)**(h*k)*ell**((h+1)*k)
            count += 1
    print(count, "configurations with overlapping contents and moduli")


def cuts(n, m):
    """Three nontrivial cuts in the fork and diagonal examples."""
    reference = [(n, n, n), (1, n, n), (n, 1, n), (n, n, n)]
    actual = []
    for a, b in [(0, 0), (1, 0), (0, 1), (2**m, 3**m)]:
        def entry(i, j, k):
            if a == b == 0:
                return int(i == j == k)
            return a*int(i == 0 and j == k) + b*int(j == 0 and i == k)
        dims = []
        for pos in range(3):
            mat = []
            for t in range(n):
                vals = []
                for i, j in product(range(n), repeat=2):
                    triple = [i, j]
                    triple.insert(pos, t)
                    vals.append(entry(*triple))
                mat.append(vals)
            dims.append(rank(mat))
        actual.append(tuple(dims))
    assert reference == actual
    assert (2**m + 3**m)**2 * 3**m <= 6**(2*m)


def main():
    if not __debug__:
        raise SystemExit("Run this check without -O.")
    overlapping()
    count = 0
    for h, length, q in product(range(1, 5), range(1, 4), (10007, 31337, 65537)):
        ratio = sharp(h, length, q)
        assert ratio >= 1
        count += 1
    print(count, "sharp examples")
    rng = Random(401)
    varied = 0
    for h, t, k in product(range(1, 4), range(1, 6), range(1, 3)):
        for v in range(1, min(h*k, t)+1):
            arbitrary(h, t, k, v, 2, rng)
            varied += 1
    print(varied, "additional rank configurations")
    for n in range(2, 14):
        cuts(n, 100+n)
    print("12 pairs of equal rank profiles, 144 rational flattenings")


if __name__ == "__main__":
    main()
