#!/usr/bin/env python3
"""Finite numerical diagnostics for the ordered difference lemma."""
from collections import Counter
from itertools import product
from math import log
from random import Random


EPS = 1e-10


def entropy(count):
    n = sum(count.values())
    return sum(k*log(n/k) for k in count.values())/n


def block(words):
    d, size = len(words[0]), len(words)
    positive = negative = marginal = 0.0
    distributions = []
    for k in range(d):
        law = Counter(w[k] for w in words)
        distributions.append(law)
        marginal += entropy(law)
        h = entropy(Counter(w[:k] for w in words))
        for t, multiplicity in law.items():
            pos = entropy(Counter((w[:k], max(w[k]-t, 0)) for w in words))
            neg = entropy(Counter((w[:k], max(t-w[k], 0)) for w in words))
            positive += multiplicity*(pos-h)/size
            negative += multiplicity*(neg-h)/size
    assert positive+negative+EPS >= log(size)
    return distributions, marginal/d, positive/d


def diagnose(words, q):
    size, d = len(words), len(words[0])
    assert size & (size-1) == 0 and len(set(words)) == size
    if size == 1:
        return 0
    s, G = size//2, log(q)
    left, right = words[:s], words[s:]
    _, h, g = block(words)
    ll, hl, gl = block(left)
    rr, hr, gr = block(right)
    discrepancy = sum(abs(a[t]-b[t]) for a, b in zip(ll, rr) for t in range(q))/(size*d)
    assert h+EPS >= (hl+hr+discrepancy**2)/2
    assert (gl+gr)/2 <= g+G*discrepancy/2+EPS
    phi = lambda z: z*(2*G-z)
    assert (gl-gr)**2/4 <= phi(g)-(phi(gl)+phi(gr))/2+G**2*discrepancy+EPS
    differences = {tuple(max(y-x, 0) for x, y in zip(l, r)) for l in left for r in right}
    assert 2*log(len(differences))+EPS >= log(s)+d*(gr-gl)-2*d*G*discrepancy
    return 1+diagnose(left, q)+diagnose(right, q)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    rng = Random(134787)
    count = tests = 0
    for d, q, size in [(6, 2, 64), (5, 3, 32), (3, 7, 64), (1, 32, 32), (8, 2, 64)]:
        universe = list(product(range(q), repeat=d))
        for rep in range(10):
            words = rng.sample(universe, size)
            if rep < 4:
                words.sort(key=(sum if rep < 2 else tuple), reverse=bool(rep % 2))
            tests += diagnose(words, q)
            count += 1
    print("Ordered lists:", count)
    print("Local difference, marginal entropy and variance checks:", tests)
