"""Finite tests for the multi-shift interpolation theorem, using only Python."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb


class Cubic:
    """F_{p^3}, represented in a power basis. Tables only for small primes."""
    def __init__(self, p):
        self.p = p
        a, b = next((a, b) for a in range(p) for b in range(1, p)
                    if all((t**3-a*t-b) % p for t in range(p)))
        # X^3 = a X + b; the cubic has no root and so is irreducible.
        self.size = p**3
        coords = [(v % p, (v // p) % p, v // p**2) for v in range(self.size)]
        self.neg = [(-i) % p + p*((-j) % p) + p**2*((-k) % p) for i, j, k in coords]
        self.add = []
        self.mul = []
        for i, j, k in coords:
            self.add.append([((i+u) % p) + p*((j+v) % p) + p**2*((k+w) % p)
                             for u, v, w in coords])
            row = []
            for u, v, w in coords:
                c = j*w + k*v
                d = k*w
                row.append(((i*u + b*c) % p) +
                           p*((i*v+j*u+a*c+b*d) % p) +
                           p**2*((i*w+j*v+k*u+a*d) % p))
            self.mul.append(row)
        self.inv = [None] + [row.index(1) for row in self.mul[1:]]
        self.gen = next(g for g in range(2, self.size)
                        if len({self.power(g, n) for n in range(self.size-1)})
                        == self.size-1)
        u = p
        s = self.power(self.add[u][1], 2)
        self.tags = [self.inv[16 % p],
                     self.mul[self.power(u, 2)][self.inv[self.mul[16 % p][s]]],
                     self.inv[self.mul[16 % p][s]]]
        assert len({self.add[self.add[self.mul[i][self.tags[0]]]
                                       [self.mul[j][self.tags[1]]]]
                          [self.mul[k][self.tags[2]]]
                    for i, j, k in product(range(p), repeat=3)}) == self.size

    def power(self, a, n):
        out = 1
        while n:
            if n & 1:
                out = self.mul[out][a]
            a = self.mul[a][a]
            n >>= 1
        return out

    def independent(self, vectors):
        pivots = {}
        for v in vectors:
            v = dict(v)
            while v:
                a = max(v)
                t = v[a]
                if a not in pivots:
                    pivots[a] = {i: self.mul[x][self.inv[t]] for i, x in v.items()}
                    break
                for i, x in pivots[a].items():
                    w = self.add[v.get(i, 0)][self.mul[self.neg[t]][x]]
                    if w:
                        v[i] = w
                    else:
                        v.pop(i, None)
            assert v, ("rank loss", len(pivots))
        return len(pivots)


def jacobian(F, r, d):
    p = F.p
    s = [r // p**i - r // p**(i+1) for i in range(d)]
    variables = [(l, F.power(F.gen, j)) for l in range(d) for j in range(s[l])]
    k = r // p**d
    assert len(variables) == r-k
    def column(i):
        u, b = i, 0
        while u % p == 0:
            b += 1
            u //= p
        roots = [F.power(c, p**((-b) % 3)) for c in F.tags]
        return {j: F.mul[u % p][F.mul[roots[l]][F.power(z, u-1)]]
                for j, (l, z) in enumerate(variables)}
    return F.independent(column(i) for i in range(k+1, r+1))


@lru_cache(maxsize=2048)
def terms(weights, total):
    if not weights:
        return ((),) if total == 0 else ()
    w = weights[-1]
    return tuple(v + (j,) for j in range(total // w+1)
                 for v in terms(weights[:-1], total-j*w))


def diagonal(F, r, D0, Di, a):
    p = F.p
    def column(b, z):
        v = {}
        for i, d in enumerate(Di):
            for j in range(z[i]+1):
                if b+z[i]-j > d+(r-1)*j:
                    value = comb(z[i], j) % p
                    if value:
                        v[(i, j, z[:i]+z[i+1:])] = value
        return v
    return F.independent(column(b, z) for b in range(D0+1)
                         for z in terms((1,)*len(Di), a-b))


def shifts(F, r, d, D0, D1, L, lo, width):
    p = F.p
    def column(alpha):
        v = {}
        for beta in product(*(range(e+1) for e in alpha)):
            if L-sum((i+1)*e for i, e in enumerate(beta)) <= D1:
                continue
            t = 1
            for a, b in zip(alpha, beta):
                t = (t*comb(a, b)) % p
            if t:
                for j, c in enumerate(F.tags[:d]):
                    v[(j, beta)] = F.mul[t][F.power(c, sum(alpha)-sum(beta))]
        return v
    return F.independent(column(alpha)
                         for b in range(D0+1)
                         for alpha in terms(tuple(range(1, r+1)), L-b)
                         if lo <= sum(alpha) <= lo+width)


def checks():
    n1 = c1 = n2 = c2 = n3 = c3 = 0
    for p in (3, 5):
        F = Cubic(p)
        for d in (1, 2, 3):
            cap = p**d
            for r in sorted(set(range(1, min(p**3, 16)+1)) |
                            {cap-1, cap, min(cap+1, p**3)}):
                v = jacobian(F, r, d)
                assert v == r-r//cap
                n1 += 1
                c1 += v
                if r == cap:
                    print("boundary", p, d, r, "rank", v)
        for r in range(1, 4):
            for D0 in range(3):
                for e in range(1, 4):
                    for Di in product(range(2), repeat=e):
                        for gap in (1, 2):
                            v = diagonal(F, r, D0, Di, r*D0+sum(Di)+gap)
                            c2 += v
                            n2 += 1
        for r in range(1, 7):
            for d, D0, D1, width in product((1, 2, 3), (0, 1), (0, 1), range(3)):
                k = r // p**d
                q = r
                bound = r*D1+Q(k*p*width, p-1)
                while q:
                    bound += D0*q
                    q //= p**d
                for gap in (1, 2):
                    L = int(bound) + gap
                    for lo in range(L+1):
                        v = shifts(F, r, d, D0, D1, L, lo, width)
                        if v:
                            n3 += 1
                            c3 += v
    print("PASS Jacobians", n1, "columns", c1)
    print("PASS diagonal", n2, "columns", c2)
    print("PASS shifted systems", n3, "columns", c3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    checks()
