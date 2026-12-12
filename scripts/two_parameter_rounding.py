#!/usr/bin/env python3
"""Exact tests of the two integer parameters, signed costs and counting integral."""
from fractions import Fraction as F
from random import Random


def records(seed):
    rng = Random(seed)
    side = [0, 0, 1, 2, 2]
    u = [rng.randrange(101, 1000) for _ in side]  # divide by 101
    t = [rng.randrange(1, 10) for _ in side]      # divide by 90
    N, M = 4, 17
    samples = [(i, j) for i in range(60) for j in range(60)]
    rng.shuffle(samples)
    seen = {}
    hits = 0
    for i, j in samples:
        coeff = [i+j, i, j]
        d, w = zip(*(divmod(coeff[z]*a, 101) for z, a in zip(side, u)))
        weighted = [sum(w[l]*t[l] for l, s in enumerate(side) if s == z) for z in range(3)]
        sig = (tuple(N*r//101 for r in w), M*w[-1]//101,
               tuple(M*r//9090 for r in weighted))
        if sig not in seen:
            seen[sig] = i, j, d
            continue
        ii, jj, prev = seen[sig]
        delta = [p-q for p, q in zip(d, prev)]
        x, y = i-ii, j-jj
        swap = x+y == 0
        z = side[:]
        if swap:
            z = [1-k if k < 2 else 2 for k in z]
            delta = [-a if s == 2 else a for s, a in zip(z, delta)]
            x, y = 0, x
        if x+y < 0:
            x, y = -x, -y
            delta = [-a for a in delta]
        L = x+y
        assert L > 0
        X = [L, x, y]
        err = [101*a-X[s]*v for a, s, v in zip(delta, z, u)]
        assert all(N*abs(v) < 101 for v in err) and M*abs(err[-1]) < 101
        for g in range(3):
            assert M*abs(sum(a*v for s,a,v in zip(z,t,err) if s == g)) < 9090
        slope = F(delta[-1], u[-1]) - F(L, 101)
        adjust = F(err[-1], 101*u[-1])
        assert slope == -F(x, 101) + adjust
        neg = False
        for k, s in enumerate(z):
            a, e = delta[k], u[k]
            if s == 0:
                assert a >= 0 and 101*a <= 2*L*e
            elif s == 1:
                assert a+slope*e == F(err[k], 101)+adjust*e
                neg |= a+slope*e < 0
            else:
                assert a-slope*e == F(e*L+err[k], 101)-adjust*e
        assert delta[-1]-slope*u[-1] == F(u[-1]*L, 101)
        hits += 1
        yield swap, min(x,y) < 0, neg, err[-1] != 0
        if hits == 75:
            return
    assert hits > 5


def costs():
    count = 0
    for q in (2, 3, 5):
        for j in range(6):
            for m in range(q*j, 30):
                for f in range(-8, 9):
                    for z in range(-10, 11):
                        assert -m*f+j*z <= 30*max(0, -f)+5*max(0, z-q*f)
                        count += 1
    print(f"PASS {count} signed vertical bounds")


def reciprocal():
    # The measure in dν/ν² of an active ray is bounded by the prime cost.
    rng = Random(53)
    d = F(19, 20)
    cost = F(0)
    integral = F(0)
    for _ in range(256):
        t = F(rng.randrange(1, 200), 10000)
        start = max(d/t, F(rng.randrange(1, 1000)))
        val = sum(F(1)/max(start,2**k) - F(1)/max(start,2**(k+1)) for k in range(22))
        assert d*val <= t
        cost += t
        integral += val
    assert 0 < d*integral <= cost
    print("PASS 256 reciprocal intervals on a 22-step mesh")


if __name__ == "__main__":
    data = [u for k in range(30) for u in records(k)]
    totals = [sum(col) for col in zip(*data)]
    assert min(totals) > 0
    print(f"PASS {len(data)} collisions, counts for swap, opposite signs, negative cost, pivot error {totals}")
    costs()
    reciprocal()
