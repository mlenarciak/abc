"""Exact finite Fourier controls for Paper 26 and ResonanceTransfer.lean.

Polynomials in a primitive Nth root are represented before specialization
in the integral cyclic group ring. No floating point decisions are made.
"""
from collections import Counter
from itertools import product
from random import Random


def convolution(v, w, N):
    out = Counter()
    for i, a in v.items():
        for j, b in w.items():
            out[(i+j) % N] += a*b
    return out


def power(v, N):
    return convolution(v, {(-i) % N: a for i, a in v.items()}, N)


def check(N, M, k, samples, w, u):
    indices = list(product(samples, repeat=2))
    t = Counter({0:1})
    base = Counter(range(M))
    for _ in range(k):
        t = convolution(t, base, N)
    c = power(t, N)
    assert sum(c.values()) == M**(2*k)
    assert k*M*c[0] >= M**(2*k)
    # Product at each sampled difference, expanded in the group ring.
    diff = Counter(((i-j) % N,(p-q) % N) for (i,p) in indices for (j,q) in indices)
    left = Counter()
    for (a,b),m in diff.items():
        xyz = ((u+(a+b)*w[0]) % N,(a*w[1]) % N,(b*w[2]) % N)
        g = Counter({0:1})
        for x in xyz:
            fac = Counter()
            for h,y in c.items():
                fac[(h*x) % N] += y
            g = convolution(g, fac, N)
        for t0, mult in g.items():
            left[t0] += m*mult
    right = Counter()
    good = 0
    negative = 0
    for i,j,z in product(c, repeat=3):
        mass = c[i]*c[j]*c[z]
        h1,h2 = (i*w[0]+j*w[1])%N, (i*w[0]+z*w[2])%N
        q = power(Counter((a*h1+b*h2)%N for a,b in indices), N)
        for t0, mult in q.items():
            right[(t0+i*u)%N] += mass*mult
        if not (h1 or h2):
            good += 1
            if N < 4*((u*i)%N) < 3*N:
                negative += 1
        elif len(samples) == N:
            # At a primitive root, all coefficients equal means zero.
            assert len(q) == N and len(set(q.values())) == 1
    assert left == right
    assert sum(left.values()) == M**(6*k) * len(indices)**2
    if len(samples) == M == N:
        # The direct kernel is zero since xi is off the sampled plane.
        assert len(left) == N and len(set(left.values())) == 1
        assert good == N and negative > 0
        return negative
    return 0


if __name__ == "__main__":
    rng = Random(924)
    tests, neg = 0,0
    for N in [3,5,7,11,13]:
        for M,k in [(N,1),(N-1,2),(2,3)]:
            for n in [N, N//2+1]:
                S = rng.sample(range(N), n)
                w = tuple(rng.randrange(1,N) for i in range(3))
                neg += check(N,M,k,S,w,rng.randrange(1,N))
                tests += 1
    print("PASS",tests,"cyclic group ring identities,",neg,"negative resonant phases in five complete grids")
