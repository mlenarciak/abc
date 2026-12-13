#!/usr/bin/env python3
"""Exact finite checks for the Gaussian projection estimates in Note 107."""
from collections import defaultdict
from fractions import Fraction as Q
from math import ceil, comb, floor
from random import Random


def pivots(rows, p=1000003):
    """Echelon pivot columns modulo p give a lower bound for rational rank."""
    basis = {}
    for row in rows:
        rem = {j: v % p for j, v in row.items() if v % p}
        while rem:
            j = min(rem)
            a = rem[j]
            if j not in basis:
                b = pow(a, -1, p)
                basis[j] = {k: b*z % p for k, z in rem.items()}
                break
            for k, z in basis[j].items():
                t = (rem.get(k, 0) - a*z) % p
                if t:
                    rem[k] = t
                else:
                    rem.pop(k, None)
    return set(basis)


def conditions(D, r, h, tau):
    # F(T)=T+i, U=iV.  Write the supported terms as Y^j V^l.
    # This is the single-factor case with unit shift and h=D*rho_infinity.
    assert 0 <= h <= r
    support = [(j, l) for j in range(D+1) for l in range(r+1)
               if j*h <= D*l <= D*r-j*(r-h)]
    assert support[-1] == (D, h)
    rows = []
    for n in range(r):
        for j in range(min(D+1, ceil((r-n)/tau))):
            # Taylor coefficients at (Y,V)=(0,-1), (1,1).
            rows.append({a: comb(l, n)*(-1)**(l-n)
                         for a, (i, l) in enumerate(support) if l >= n and i == j})
            rows.append({a: comb(l, n)*comb(i, j)
                         for a, (i, l) in enumerate(support) if l >= n and i >= j})
    return support, rows


def mul(P, R):
    A = defaultdict(int)
    for (j, l), v in P.items():
        for (u, w), z in R.items():
            A[j+u, l+w] += v*z
    return {p: v for p, v in A.items() if v}


def witnesses(bound):
    # The three polynomials have (D,r,h) = (3,1,0), (3,1,1), (7,2,1).
    examples = {}
    for h in (0, 1):
        examples[3, 1, h] = {(0, 0): 1, (0, 1): 1, (2, h): -6, (3, h): 4}
    examples[7, 2, 1] = {
        (0, 0): 1, (0, 1): 2, (0, 2): 1, (4, 1): -140,
        (5, 1): 336, (6, 1): -280, (7, 1): 80,
    }
    out = {}
    for (D, r, h), P in examples.items():
        R = {(0, 0): 1}
        for n in range(1, bound//D+1):
            R = mul(R, P)
            out[n*D, n*r, n*h] = R
    return out


def jet_checks():
    new = Q(1, 2)
    ref = witnesses(24)
    lower = 0
    for tau in (new, Q(1, 3), Q(1, 4), Q(2, 5), Q(2, 3), Q(3, 4)):
        cases = possible = 0
        for D in range(1, 25 if tau == new else 13):
            for r in range(floor(tau*D/2)+1, floor(tau*D)+1):
                for h in range(r+1):
                    support, rows = conditions(D, r, h, tau)
                    size = len(support)
                    lead = pivots(rows)
                    free = size-1 not in lead
                    possible += free
                    cases += 1
                    if tau != new:
                        continue
                    candidates = [P for (d, a, b), P in ref.items()
                                  if d <= D and (a, b) == (r, h)]
                    assert len(candidates) <= 1
                    assert len(lead) == size-len(candidates), (D, r, h, size, len(lead))
                    assert free == ((D, r, h) in ref)
                    if candidates:
                        # Integer witness plus modular rank certificate.
                        P, = candidates
                        assert P.keys() <= set(support)
                        assert free == ((D, h) in P)
                        lower += not free
                        for row in rows:
                            assert sum(P.get(support[i], 0)*a for i, a in row.items()) == 0
        print("tau, systems, final column free modulo 1000003", tau, cases, possible)
        if tau == new:
            assert cases == 567 and possible == len(ref) == 19 and lower == 39


def factor_checks():
    # Several unequal factors. A second calculation using local
    # numerator and denominator orders verifies the common hull widths.
    rng = Random(107)
    count = strict = 0
    for _ in range(400):
        e, k = rng.randint(2, 8), rng.randint(1, 7)
        M = e*k
        lengths = [1]*M
        while len(lengths) > 2 and rng.randrange(4) != 0:
            lengths[rng.randrange(len(lengths)-1)] += lengths.pop()
        t = [rng.randint(-40, 40) for _ in range(5)]
        if not any(t):
            t[0] = 1
        t.append(-sum(t))
        S = sum(max(0, v) for v in t)
        theta = [Q(v, S*M) for v in t]
        omega = [sum(max(0, d*w) for w in theta) for d in lengths]
        assert sum(omega) == 1
        assert omega == [Q(d, M) for d in lengths]
        tau = rng.choice([Q(1, 2), Q(3, 4), Q(2, 3), Q(1, 3)])
        n, h = tau.numerator, tau.denominator
        D = rng.randint(4, 17)*h
        # Root orders at each polynomial prime are in [0,tau].
        # Repetition h times ensures integral total order.
        profiles = [[a for _ in range(D//h)
                     for a in [n if rng.randrange(4) else rng.randrange(n)]*h]
                    for _ in lengths]
        r = [sum(p)//h for p in profiles]
        R = sum(w*a for w, a in zip(omega, r))
        if 2*R <= D*tau:
            continue
        local = []
        for p, a in zip(profiles, r):
            # Compute h times each term order. Roots with equal
            # valuations give identical minimum problems.
            orders = {x: min(max(0, h*a-n*j)+j*x for j in range(D+1)) for x in set(p)}
            assert all(n*b >= h*a*x for x, b in orders.items())
            total = Q(sum(orders[x] for x in p), h)
            assert tau*total >= a*a
            local.append(total)
        cost = sum(w*x*x for w, x in zip(omega, r))
        assert cost >= R*R
        strict += cost > R*R
        assert 2*sum(w*n for w, n in zip(omega, local)) >= 2*cost/tau > D*R
        count += 1
    assert count > 300 and strict > 200
    print("multiple factors, strict weighted-square gain", count, strict)


def critical_check():
    # In the coordinate U=iV take G=(V+1)(V+4), its mirror R=(V-1)(V-4).
    # At V=2, G/R=-9.  G+9R=10(V-2)^2.
    for t in range(-40, 41):
        G, R = (t+1)*(t+4), (t-1)*(t-4)
        assert G+9*R == 10*(t-2)**2
        assert (2*t+5)*R-(2*t-5)*G == -10*(t-2)*(t+2)
    # Check the two Galois components of U+i at several powers U=Z^3.
    # (Z-i)(Z^2+iZ-1)=Z^3+i over the Gaussian integers.
    for z in range(1, 150):
        assert (z*z+1)*((z*z-1)**2+z*z) == z**6+1
        assert z*(z*z-1)+z == z**3
        assert z*z-(z*z-1) == 1


def box_checks():
    cases = 0
    for tau in (Q(1, 7), Q(1, 3), Q(1, 2), Q(2, 3), Q(3, 4), Q(9, 10)):
        for t in (Q(3, 5), Q(2, 3), Q(3, 4), Q(11, 12), Q(1)):
            s = tau*t
            D = 2+floor((4*tau**2+4*tau)/(s*(2*s-tau)))
            J = floor(D*s/tau)
            assert 0 < J <= D
            cost = 2*sum(ceil(tau*max(0, J-j)) for j in range(D))
            assert cost <= tau*J*(J+1)+2*J
            assert 2*D*J*s > s*D*(D-1)/2+cost
            cases += 1
    print("finite box contradictions", cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    critical_check()
    box_checks()
    jet_checks()
    factor_checks()
    print("PASS")
