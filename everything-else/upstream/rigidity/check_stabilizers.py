"""Finite checks for the stabilizer classification, Section 2 of Note 00Y.

Exhaustive at s=2, p=3. Higher lengths use deterministic test elements.
Only the prime subring of the Witt ring is tested.
"""
from functools import lru_cache
from itertools import product
from math import factorial
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def parameters(s, p):
    for b in range(s + 1):
        for h in product(range(s + 1), repeat=s - 1):
            h += (s,)
            if any(j > i + b for i, j in zip(h, h[1:])):
                continue
            for alpha in range(0, p**h[0], p**max(0, h[0] - (s - b))):
                yield b, h, alpha


def group(s, p):
    q = p**s
    inv = [pow(factorial(i), -1, q) for i in range(s + 1)]

    def mul(g, f):
        v, z = g
        w, t = f
        u = tuple((v[j] + sum(w[j - i] * z**i * inv[i] for i in range(j + 1))) % q
                  for j in range(s))
        return u, (z + t) % q

    def dilation(g, r):
        v, z = g
        return tuple(v[j] * r**(j + 1) % q for j in range(s)), z * r % q

    def graph(b, alpha, t):
        z = p**b * t
        return tuple(alpha * t * z**j * inv[j + 1] % q for j in range(s)), z % q

    def member(g, b, h, alpha):
        v, z = g
        x, r = divmod(z, p**b)
        a, _ = graph(b, alpha, x)
        return r == 0 and all((v[j] - a[j]) % p**h[j] == 0 for j in range(s))

    @lru_cache(maxsize=16384)
    def truncated(x, length):
        # z = sum p^i [z_i] in W_s(F_p). Keep the first 'length' slots.
        low = 0
        for i in range(length):
            low += p**i * pow(((x - low) // p**i) % p, p**(s - 1), q)
        assert low % p**length == x % p**length
        return low % q

    def normalize(g, b, h, alpha):
        v, z = g
        t = truncated(z, b)
        y = ((z - t) % q) // p**b
        base, eta = graph(b, alpha, y)
        a, w = [], []
        for j in range(s):
            r = (v[j] - sum(a[i] * t**(j-i) * inv[j-i] for i in range(j))) % q
            w.append(truncated((r - base[j]) % q, h[j]))
            a.append((r - w[-1]) % q)
        left, right = (tuple(w), t), (tuple(a), eta)
        assert member(right, b, h, alpha)
        assert mul(left, right) == g
        return left

    return mul, dilation, graph, member, normalize


def exhaust():
    s, p, q = 2, 3, 9
    mul, dilate, _, member, normalize = group(s, p)
    e = ((0, 0), 0)
    center = ((0, 3), 0)
    elements = list(product(product(range(q), repeat=s), range(q)))
    # Starting with a known subgroup, close under right multiplication
    # by its members and the new generator's two dilates.
    def extend(subgroup, g):
        gens = list(subgroup - {e}) + [g, dilate(g, -1)]
        out, stack = set(subgroup), list(subgroup)
        while stack:
            x = stack.pop()
            for y in gens:
                v = mul(x, y)
                if v == center:
                    return None
                if v not in out:
                    stack.append(v)
                    out.add(v)
        return frozenset(out)

    trivial = frozenset([e])
    seen, todo = {trivial}, [trivial]
    while todo:
        h = todo.pop()
        for x in elements:
            if x in h:
                continue
            k = extend(h, x)
            if k and k not in seen:
                seen.add(k)
                todo.append(k)
    predicted = []
    for arg in parameters(s, p):
        subgroup = frozenset(x for x in elements if member(x, *arg))
        predicted.append(subgroup)
        b, h, _ = arg
        classes = {normalize(x, *arg) for x in elements}
        assert len(classes) == p**(b + sum(h))
        assert len(classes) * len(subgroup) == len(elements)
    assert seen == set(predicted) and len(seen) == len(predicted)
    print(f"PASS s=2 p=3: all {len(seen)} stable subgroups with central separation")


def tests(s, p):
    mul, dilate, graph, member, norm = group(s, p)
    q = p**s
    random = Random(52347 * s + p)
    def element():
        return tuple(random.randrange(q) for _ in range(s)), random.randrange(q)
    def in_group(b, h, alpha):
        v, z = graph(b, alpha, random.randrange(q))
        return tuple((v[j] + random.randrange(q) * p**h[j]) % q for j in range(s)), z

    def admissible(arg):
        # Existence of a linear form vanishing on H modulo p^2,
        # with unit coefficient on at least one of the tested lines.
        b, h, alpha = arg
        bad_a = h[0] >= 2 and any((alpha + c * p**b) % p**2 == 0 for c in range(p**2))
        bad_b = any(a * p**h[0] % p**2 == 0 and
                    (a * alpha + p**b) % p**2 == 0 for a in range(p**2))
        return not bad_a, not bad_b

    both, optimal, N = [], [], 0
    d = 1 + s * (s + 1) // 2
    for arg in parameters(s, p):
        b, h, alpha = arg
        ok_a, ok_b = admissible(arg)
        if ok_b:
            assert b + sum(h) >= d
            if b + sum(h) == d:
                optimal.append(arg)
        if ok_a and ok_b:
            both.append(arg)
        N += 1
        g = element()
        x, y = in_group(*arg), in_group(*arg)
        assert member(x, *arg) and member(mul(x, y), *arg)
        assert norm(g, *arg) == norm(mul(g, x), *arg)
        r = pow(random.randrange(1, p), p**(s - 1), q)
        assert pow(r, p, q) == r
        assert member(dilate(y, r), *arg)
        assert dilate(norm(g, *arg), r) == norm(dilate(g, r), *arg)
        assert graph(b, alpha, 10) == mul(graph(b, alpha, 3), graph(b, alpha, 7))
    assert both == [(1, tuple(range(1, s + 1)), 0)]
    if s >= 3:
        assert optimal == both
    print(f"PASS s={s} p={p}: {N} sets of parameters, one survivor for both lines")


if __name__ == "__main__":
    exhaust()
    for pair in [(2, 3), (3, 5), (4, 5), (4, 7)]:
        tests(*pair)
