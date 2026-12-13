"""Exact finite controls for the fourth-power Fourier minorant.

The polynomial K is tested via two expansions in the integral cyclic
group ring, after clearing denominators. No numerical root approximations
or floating point comparisons are used.
"""
from collections import Counter
from itertools import product
from math import prod
from random import Random


def convolution(v, w, N=0):
    out = Counter()
    for i, a in v.items():
        for j, b in w.items():
            out[(i+j) % N if N else i+j] += a*b
    return out


def single(M):
    a = Counter({j:M-abs(j) for j in range(1-M,M)})
    f = convolution(a,a)
    assert sum(f.values()) == M**4
    assert 8*M*f[0] >= M**4
    for j in range(-2*M-2,2*M+3):
        assert f[j] == f[-j] and f[j] >= 0
        assert M*M*a[j] <= 8*f[j]
        d = 2*f[j] - f[j-1] - f[j+1]
        assert d == 2*a[j] - a[j+M] - a[j-M]
        assert M*M*d <= 16*f[j]
    return f


def coefficients(M, wt):
    den = sum(wt)
    f = [single(m) for m in M]
    k = {}
    for h in product(*(range(1-2*m,2*m) for m in M)):
        base = prod(g[j] for g,j in zip(f,h))
        correction = sum(wt[i]*M[i]**2*(2*f[i][j] - f[i][j-1] - f[i][j+1]) *
                         prod(f[l][u] for l,u in enumerate(h) if l != i)
                         for i,j in enumerate(h))
        k[h] = 64*den*base - correction
        assert k[h] >= 48*den*base >= 0
    assert sum(k.values()) == 64*den*prod(M)**4
    assert k[tuple(0 for _ in wt)] * 8**len(wt)*prod(M) >= 48*den*prod(M)**4
    return k, f


def expansion(N, M, wt, k, x):
    # Compare K's coefficient formula with F-products and sine shifts.
    den = sum(wt)
    shift = Counter({0:64*den})
    straight = Counter({0:1})
    for i,v in enumerate(x):
        d = Counter(j*v % N for j in range(M[i]))
        dc = Counter((-j)*v % N for j in range(M[i]))
        power = convolution(d,dc,N)
        straight = convolution(straight,convolution(power,power,N),N)
        shift[0] -= 2*M[i]**2*wt[i]
        shift[v%N] += M[i]**2*wt[i]
        shift[-v%N] += M[i]**2*wt[i]
    straight = convolution(straight,shift,N)
    fourier = Counter()
    for h,w in k.items():
        fourier[sum(a*b for a,b in zip(h,x)) % N] += w
    assert straight == fourier


def projected_mass(M, wt, k, f, e, n):
    # First n coordinates active. Remaining coordinates are tiny.
    tiny = Counter({0:1})
    for g, v in zip(f[n:],e[n:]):
        factor = Counter()
        for h,a in g.items():
            factor[h*v] += a
        tiny = convolution(tiny, factor)
    W = tiny[0]
    assert W > 0 and max(tiny.values()) == W
    total = centered = 0
    for h,w in k.items():
        if sum(a*b for a,b in zip(h,e)) == 0:
            total += w
            if not any(h[:n]):
                centered += w
    den = sum(wt)
    assert 48*den*prod(g[0] for g in f[:n])*W <= centered <= total <= 64*den*prod(M[:n])**4*W


def distance(N, M, wt):
    sine4 = {4:(0,2,4,2), 6:(0,1,3,4,3,1)}[N]
    den = sum(wt)
    cases = good = 0
    for x in product(range(N), repeat=len(wt)):
        cases += 1
        if sum(m*m*a*sine4[i] for i,a,m in zip(x,wt,M)) < 64*den:
            assert sum(m*min(i,N-i)*a for i,a,m in zip(x,wt,M)) < 2*N*den
            good += 1
    return cases, good


if __name__ == "__main__":
    rng = Random(260026)
    for M in range(1,151):
        single(M)
    kernels = expansions = masses = cases = positives = 0
    for dim, maxM in ((2,9),(3,5),(4,3)):
        widths = [[j]*dim for j in range(1,maxM+1)]
        widths += [[rng.randrange(1,maxM+1) for _ in range(dim)] for _ in range(10)]
        for M in widths:
            wt = [rng.randrange(1,17) for _ in range(dim)]
            k, f = coefficients(M, wt)
            kernels += 1
            for N in (3,4,5,6,7,17):
                x = [rng.randrange(N) for _ in wt]
                expansion(N,M,wt,k,x)
                expansions += 1
                e = [rng.randint(-20,20) for _ in wt]
                for n in range(dim+1):
                    projected_mass(M,wt,k,f,e,n)
                    masses += 1
        widths = [[j]*dim for j in range(1,41)]
        widths += [[rng.randrange(1,15) for _ in range(dim)] for _ in range(12)]
        for M in widths:
            for N in (4,6):
                a,b = distance(N,M,wt)
                cases += a
                positives += b
    print("PASS 150 one-variable kernels,",kernels,"product kernels,",
          expansions,"cyclic expansions,",masses,"projected masses,",
          positives,"of",cases,"positive distance tests")
