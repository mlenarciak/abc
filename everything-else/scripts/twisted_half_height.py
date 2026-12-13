"""Exact endpoint checks for the step-two projective height inequality."""
from fractions import Fraction
from itertools import product
from math import gcd, lcm
from random import Random


def height_exp(entries):
    # Exponential of the usual projective height.
    denominator = lcm(*(x.denominator for x in entries))
    numerators = [x.numerator * (denominator//x.denominator) for x in entries]
    return max(map(abs, numerators)) // gcd(*numerators)


def vp(a, p):
    s = 0
    assert a
    while a%p == 0:
        a //= p
        s += 1
    return s


def ceil_ratio(x,m):
    return -((-x)//m)


def endpoints(V, p, lifts, f):
    m = len(lifts)
    K = 2*(m+2)
    positions = []
    for i, (v,w) in enumerate(zip(lifts,f)):
        assert (v-i)%m == 0
        k = vp(w.numerator,p)-vp(w.denominator,p)
        j = m*k-v
        u = ceil_ratio((m+2)*j,m)
        end = ceil_ratio((m+2)*(j+1),m)
        shift = (m+2)*k
        for r in (u-1,u,end,end+1):
            x = r-shift
            assert (u <= r <= end) == (0 <= 2*m*x+K*v < K+2*m)
        positions.append((u,end,i,k,w*w*Fraction(V)**(-k)))
    positions.sort()
    assert sum(v-u for u,v,_,_,_ in positions) == m+2
    assert all(positions[i][1] <= positions[i+1][0] for i in range(m-1))
    first, last = positions[0][0], positions[-1][1]
    prev = next((i for i in range(m-2,-1,-1)
                 if positions[i][4] != positions[-1][4]), -1)
    left = positions[prev+1][0]-first
    right = (positions[prev][1]-first) if prev >= 0 else 0
    assert last-first >= m+2 + left-right
    outcome = 0 if prev < 0 else 1 + (positions[prev][3]-positions[-1][3])%2
    return [(x-(m+2)*k,i) for a,b,i,k,_ in positions for x in (a,b)],outcome


def trial(V,Q,p,lifts,f,rho,common):
    K = 2*(len(lifts)+2)
    assert (V-1)%(Q*Q) == 0 and vp(V,p) == 2 and p**4 >= V
    for v in f:
        assert gcd(v.denominator,Q)==1 and (v.numerator-v.denominator)%Q == 0
    w = [fj*common/r for fj,r in zip(f,rho)]
    coords,code = endpoints(V,p,lifts,f)
    fcols = [Fraction(V)**x*f[i]**K for x,i in coords]
    wcols = [Fraction(V)**x*w[i]**K for x,i in coords]
    corrected = height_exp(fcols)
    base = height_exp(wcols)
    assert Q**K <= (2**K)*corrected
    assert corrected <= max(common,*rho)**K*base
    return code


def main():
    arithmetic = 0
    for q in range(2,20):
        for v in range(1+q*q, 5000, q*q):
            for d in range(1,18):
                for i in (-8,-3,-1,0,1,2,7):
                    n = d+i*q
                    if not n:
                        continue
                    g = gcd(n*n,v)
                    u = v*(2*n*d-d*d)-n*n
                    assert u and u%(q*q*g) == 0
                    assert q*q*g <= 4*v*abs(n*d)
                    arithmetic += 1
    rng = Random(260611)
    counts = [0]*3
    for Q in range(3,121):
        V = Q*Q+1
        for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113):
            if p*p > V or p**4 < V or vp(V,p) != 2:
                continue
            c = [j for j in range(1,17) if gcd(j,Q*p)==1]
            for m, r in product(range(2,12), range(30)):
                lifts = [i+m*rng.randrange(-3,4) for i in range(m)]
                rho = [rng.choice(c) for _ in range(m)]
                common = rng.choice(c)
                vals = [Fraction(1)]
                for k in (-1,0,1):
                    for j in (-3,-1,1,2):
                        v = Fraction(1+j*Q)
                        if vp(v.numerator,p) == 0:
                            vals.append(v * Fraction(V)**k)
                # A nonzero rational Q-unit of p-valuation exactly one.
                a = next(a for a in range(1,4*Q+1)
                         if (a*p-1)%Q == 0 and a%p)
                vals += [Fraction(a*p),Fraction(1,a*p)]
                if r < 2:
                    vals = [Fraction(1)]
                f = [rng.choice(vals) for _ in range(m)]
                code = trial(V,Q,p,lifts,f,rho,common)
                counts[code] += 1
    assert min(counts) > 0
    print(f"Arithmetic height checks {arithmetic}, end runs (one, rational, quadratic) {counts}.")


if __name__ == "__main__":
    main()
