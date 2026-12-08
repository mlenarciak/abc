"""Verify the four elliptic and Farey cup-product controls at levels 80 through 140.

Requires Python 3, NumPy and PARI/GP. Set GP to the executable if it is
outside PATH. ellmoddegree reports the normalized degree delta / c_E^2.
"""
import ast
import math
import os
import shutil
import subprocess
import numpy as np


def analyze_surface(N, hecke_poly_coeffs):
    units = [a for a in range(N) if math.gcd(a, N) == 1 and a % 5 in (1, 4)]
    labels, lookup = [], {}
    for c in range(N):
        for d in range(N):
            if math.gcd(math.gcd(c, d), N) > 1 or (c, d) in lookup:
                continue
            for a in units:
                lookup[c * a % N, d * a % N] = len(labels)
            labels.append((c, d))

    def idx(c, d):
        return lookup[c % N, d % N]

    S = [idx(d, -c) for c, d in labels]
    R = [idx(d, -c - d) for c, d in labels]
    T = [idx(c, d + c) for c, d in labels]
    assert sum(1 for i, j in enumerate(S) if i == j) == 0
    assert sum(1 for i in range(len(labels)) if R[i] == i) == 0
    edges = [i for i, j in enumerate(S) if i < j]
    E = len(edges)
    vec = np.zeros((len(labels), E), dtype=int)
    for k, i in enumerate(edges):
        vec[i, k] = 1
        vec[S[i], k] = -1
    tri = [i for i in range(len(labels)) if i == min(i, R[i], R[R[i]])]
    closed = np.array([vec[i] + vec[R[i]] + vec[R[R[i]]] for i in tri])
    cusp = {}
    for i in range(len(labels)):
        j = i
        while j not in cusp:
            cusp[j] = i
            j = T[j]
    pot = {cusp[0]: np.zeros(E, dtype=int)}
    tree = []
    while len(pot) < len(set(cusp.values())):
        start = len(tree)
        for k, i in enumerate(edges):
            a, b = cusp[i], cusp[S[i]]
            if (a in pot) != (b in pot):
                pot[b if a in pot else a] = pot[a] + vec[i] if a in pot else pot[b] - vec[i]
                tree.append(k)
        assert start < len(tree)
    G = np.array([vec[i] - pot[cusp[S[i]]] + pot[cusp[i]] for i in edges])

    def path(n, d):
        v = np.zeros(E, dtype=int)
        if d == 0:
            return v
        if d < 0:
            n, d = -n, -d
        u, w, a, c = 0, 1, 1, 0
        while d:
            q, r = divmod(n, d)
            b, h = q * a + u, q * c + w
            det = a * h - b * c
            assert abs(det) == 1
            v += vec[idx(c, h * det)]
            u, w, a, c = a, c, b, h
            n, d = d, r
        return v

    w_unit = next(u for u in range(1, N) if math.gcd(u, N) == 1 and u % 5 in (2, 3))
    W = G @ np.array([vec[idx(w_unit * labels[i][0], w_unit * labels[i][1])] for i in edges])

    def build_Tp(p):
        assert math.gcd(p, N) == 1
        invp = pow(p, -1, N)
        B_s = (invp * p - 1) // N
        mats = [(1, k, 0, p) for k in range(p)] + [(1 + B_s * N, B_s, N * p, p)]
        H_rows = []
        for i in edges:
            c, d = labels[i]
            if c == 0:
                c = N
            while math.gcd(c, d) > 1:
                d += N
            a = pow(d, -1, c) if c > 1 else 0
            b = (a * d - 1) // c
            row = np.zeros(E, dtype=int)
            for A, B, C, D in mats:
                row += path(A * b + B * d, C * b + D * d) - path(A * a + B * c, C * a + D * c)
            H_rows.append(row)
        return G @ np.array(H_rows)

    I = np.eye(E, dtype=int)
    blocks = [closed, I[tree], W + I]
    for (p, c0, c1, c2) in hecke_poly_coeffs:
        Tp = build_Tp(p)
        blocks.append(c2 * (Tp @ Tp) + c1 * Tp + c0 * I)
    constraints = np.vstack(blocks)
    cup2 = sum((np.outer(vec[i], vec[R[i]]) - np.outer(vec[R[i]], vec[i]) for i in tri))

    def gp(a):
        return '[' + ';'.join(','.join(map(str, row)) for row in a) + ']'

    script = ''
    for name, a in [('C', np.vstack((closed, I[tree]))), ('U', constraints), ('M', cup2)]:
        script += name + '=' + gp(a) + ';\n'
    script += '''
Z = matkerint(C); A = Z~ * M * Z / 2;
V = matkerint(U); B = V~ * M * V / 2;
print([matsize(Z)[2], matdet(A), matsize(V)[2], matsnf(B), denominator(A), denominator(B), A == -A~, B == -B~]);
'''
    return gp_vector(script)


def gp_vector(script):
    executable = os.environ.get("GP") or shutil.which("gp")
    if not executable:
        raise RuntimeError("Install PARI/GP or set GP to its executable")
    run = subprocess.run(
        [executable, "-fq", "-s", "256M"], input=script + "\n",
        capture_output=True, text=True, check=True,
    )
    if run.stderr.strip():
        raise RuntimeError(f"PARI reported: {run.stderr.strip()}")
    # Missing, partial, or extra output cannot satisfy the expected vector.
    return ast.literal_eval(run.stdout.strip())


def verify(level, model, degree, size, rank, expected_traces):
    primes = [p for p, _ in expected_traces]
    elliptic = gp_vector(
        f"E=ellinit({model}); P={primes}; "
        "print([ellglobalred(E)[1],ellmoddegree(E),#ellisomat(E,,1)[1],"
        "vector(#P,i,ellap(E,P[i]))])"
    )
    expected = [5*level, degree, size, [a for _, a in expected_traces]]
    if elliptic != expected:
        raise ValueError(f"Level {level}: elliptic data {elliptic}, expected {expected}")
    polynomials = []
    for p, a in zip(primes, elliptic[3]):
        # A quartic character modulo 5 takes values ±i on 2 and 3.
        if p % 5 in (2, 3):
            polynomials.append((p, a*a, 0, 1))
        elif p % 5 in (1, 4):
            sign = 1 if p % 5 == 1 else -1
            polynomials.append((p, -sign*a, 1, 0))
        else:
            raise ValueError("Hecke test requires a prime away from 5")
    surface = analyze_surface(level, polynomials)
    expected = [rank, 1, 4, [degree//4]*4, 1, 1, 1, 1]
    if surface != expected:
        raise ValueError(f"Level {level}: surface data {surface}, expected {expected}")
    print(f"Level {level}: elliptic {elliptic}; Hecke (p,c0,c1,c2) {polynomials}; "
          f"H1 rank {rank}, determinant 1, packet rank 4, Smith {surface[3]}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so Farey incidence assertions are checked")
    verify(80, [0,-1,0,-3,2], 16, 2, 26, [(3,2),(11,4)])
    verify(90, [1,-1,0,-27,81], 64, 4, 42, [(7,-2),(11,-2)])
    verify(110, [1,-1,1,-15,87], 176, 1, 58, [(3,-3),(7,-1)])
    verify(140, [0,0,0,-40,100], 144, 1, 74, [(3,-3)])
    print("PASS: all four elliptic and integral Farey packet controls")
