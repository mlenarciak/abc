"""Exact finite checks for Note 99, including both signed Taylor centres.

The weights are positive rational substitutes for log prime, since the finite
comparisons hold for all such weights. No asymptotic assertion is tested.
"""
from collections import Counter
from fractions import Fraction as R
from itertools import product
from math import ceil, gcd

count = Counter()


def mul(z, w):
    x, y = z
    a, b = w
    return (a*x-b*y, a*y+b*x)


def bar(z):
    return z[0], -z[1]


def norm(z):
    return z[0]**2 + z[1]**2


def gpow(z, n):
    t = (1, 0)
    for _ in range(n):
        t = mul(z, t)
    return t


def branch(U, q):
    a, b = (U, 1), (q, 0)
    while norm(b) > 0:
        u, v = mul(a, bar(b))
        d = norm(b)
        x, y = mul(((2*u+d)//(2*d), (2*v+d)//(2*d)), b)
        a, b = b, (a[0]-x, a[1]-y)
    assert norm(a) == q
    return a


def factors(F):
    p = 2
    while p*p <= F:
        if F % p == 0:
            e = 0
            while F % p == 0:
                e += 1
                F //= p
            yield p, e
        p += 1
    if F != 1:
        yield F, 1


def mean(w, z):
    return sum(w[p]*z[p] for p in w)


def spread(w, z):
    return sum(w[p]*w[q]*abs(z[p]-z[q]) for p in w for q in w)


def common(w, z):
    return sum(w[p]*w[q]*min(z[p], z[q]) for p in w for q in w)


def controls(U, e, w, primes):
    # All splittings and all choices of the rational square divisor g.
    for ind in product(*(range(d+1) for d in e.values())):
        E = dict(zip(e, ind))
        alpha = (1, 0)
        for q in e:
            alpha = mul(alpha, gpow(primes[q], E[q]))
        a, b = alpha
        A = norm(alpha)
        assert gcd(a, b) == 1 and gcd(a, A) == 1 and (U*a+b) % A == 0
        v, h = mul((U, 1), bar(alpha))
        assert v % A == h % A == 0
        beta = (v//A, h//A)
        assert mul(alpha, beta) == (U, 1)
        f = {q: R(E[q], e[q]) for q in e}
        z = {q: 2*f[q]-1 for q in e}
        V = spread(w, f)
        assert 0 <= V == 2*(mean(w, f)-common(w, f)) <= R(1, 2)
        J = mean(w, {q: abs(z[q]) for q in e})
        M = mean(w, z)
        assert V <= J-(J**2+M**2)/2
        if sum(E.values()) == 1:
            q = next(q for q in e if E[q])
            if e[q] == 2:
                assert V == w[q]*(1-w[q])
                count["half primes"] += 1
        count["splittings"] += 1
        for powers in product(*(range(min(E[q], e[q]-E[q])+1) for q in e)):
            g = 1
            W = R(0)
            for q, j in zip(e, powers):
                g *= q**j
                W += R(2*j, e[q])*w[q]
            x0, y0 = mul(alpha, bar(beta))
            assert x0 % g == y0 % g == 0
            x, y = x0//g, y0//g
            assert g*g*(x*x+y*y) == U**2+1
            assert mul((U, -1), mul(alpha, alpha)) == (A*g*x, A*g*y)
            d = gcd(x, y)
            assert all(d % q**(min(E[q], e[q]-E[q])-j) == 0
                       for q, j in zip(e, powers))
            dd = d
            for q, j in zip(e, powers):
                dd //= q**(min(E[q], e[q]-E[q])-j)
            assert dd == 1
            T = 1-W
            assert J <= T and T-V >= T-J+(J**2+M**2)/2 >= T**2/2
            if abs(M) == J == T:
                assert T-V >= T**2
                count["coherent"] += 1
            count["mixed"] += abs(M) < J
            count["nonprimitive"] += d > 1
            count["g > 1"] += g > 1
            count["representations"] += 1


def val(n, q):
    assert n
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def layer(w, f, D):
    heights = sorted({R(0), *f.values()})
    rows = [(b, b-a, sum(w[q] for q in w if f[q] >= b))
            for a, b in zip(heights, heights[1:])]
    delta = {q: sum((d*s for t, d, s in rows if t <= f[q]), R(0))
             for q in w}
    J = common(w, f)
    assert mean(w, delta) == J == sum(d*s*s for t, d, s in rows)
    costs = [sum((d*max(s-R(l, D), R(0)) for t, d, s in rows), R(0))
             for l in range(D+1)]
    assert costs[0] == mean(w, f) and costs[-1] == 0
    assert 2*sum(costs[1:]) <= D*J
    for q in w:
        assert all(P + f[q]*R(l, D) >= delta[q] for l, P in enumerate(costs))
    return J, delta, [ceil(D*P) for P in costs]


def signed(U, e, w, primes, seed):
    D = 7
    z = {q: R(seed[q], e[q]) for q in e}
    assert z[2] == 0
    alpha = (1, 0)
    for q in e:
        t = primes[q] if z[q] >= 0 else bar(primes[q])
        alpha = mul(alpha, gpow(t, abs(seed[q])))
    a, b = alpha
    if not b:
        return
    assert a and gcd(a, b) == 1
    data = [layer(w, {q: max(s*z[q], R(0)) for q in e}, D) for s in (1, -1)]
    assert spread(w, z) == 2*(mean(w, {q: abs(z[q]) for q in e}) -
                              sum(row[0] for row in data))
    Q = 1
    for q in e:
        need = ceil(D*e[q]*sum(row[1][q] for row in data))
        Q *= q**need
        if not need:
            continue
        assert gcd(a, q) == 1
        s = 1 if seed[q] > 0 else -1
        # The signed centre is at (Z,Y)=(-i,-s*i).
        P = primes[q]
        Z, Y = (U, 1), (-b, s*a)
        assert val(norm(Y), q) == abs(seed[q])
        assert all(c % q**abs(seed[q]) == 0 for c in
                   mul(Y, bar(gpow(P, abs(seed[q])))))
        mod = q**need
        divisor = bar(gpow(P, need))
        for l, k in enumerate(data[int(s < 0)][2]):
            t = mul(gpow(Z, k), gpow(Y, l))
            assert all(c % mod == 0 for c in mul(t, divisor))
            count["local jets"] += 1
    # (1+Z^2)^k(1+Y^2)^l has the two required Taylor orders.
    for l in range(D//2+1):
        k = max(row[2][l] for row in data)
        assert ((U*U+1)**k*norm(alpha)**l) % Q == 0
        count["rational jets"] += 1
    count["signed"] += 1
    count["both signs"] += min(z.values()) < 0 < max(z.values())
    count["large slopes"] += any(abs(x) > 2 for x in z.values())


for U in [*range(1, 400, 2), *(13*29**n for n in (1, 2, 3, 5, 8, 10))]:
    e = dict(factors(U*U+1))
    primes = {q: branch(U, q) for q in e}
    total = sum(d*q.bit_length() for q, d in e.items())
    w = {q: R(d*q.bit_length(), total) for q, d in e.items()}
    assert sum(w.values()) == 1 and e[2] == 1
    controls(U, e, w, primes)
    for j in range(5):
        row = {q: (0 if q == 2 else ((j+1)*(i+1)+q+j) % 11-5)
               for i, q in enumerate(e)}
        signed(U, e, w, primes, row)
    count["inputs"] += 1

assert all(count[key] > 0 for key in ("mixed", "nonprimitive", "large slopes",
                                       "both signs", "g > 1", "half primes"))
print("PASS", dict(sorted(count.items())))
