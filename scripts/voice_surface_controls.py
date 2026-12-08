"""Independent Farey cohomology & cup-product controls for N'=80, 90, 110, 140.

Verifies the exact identity c_E^2 * phi(d) * n = m * delta_0 on singleton-class
targets with p=2 bad (N'=110 multiplicative I_11; N'=140 additive IV*) and
tests non-singleton 2-isogeny targets (N'=80 additive at 2^4; N'=90 additive at 3^2).
"""
import math
import os
import shutil
import subprocess
import numpy as np


def analyze_surface(N, hecke_poly_coeffs, target_label):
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

    script = 'default(parisizemax, 1000000000);\n'
    for name, a in [('C', np.vstack((closed, I[tree]))), ('U', constraints), ('M', cup2)]:
        script += name + '=' + gp(a) + ';\n'
    script += '''
Z = matkerint(C); A = Z~ * M * Z / 2;
V = matkerint(U); B = V~ * M * V / 2;
print("H1_rank=", matsize(Z)[2], " det=", matdet(A), " | packet_rank=", matsize(V)[2], " SNF=", matsnf(B));
'''
    exe = os.environ.get('GP') or shutil.which('gp')
    out = subprocess.run([exe, '-q', '-f'], input=script, text=True, capture_output=True, check=True)
    print(f"=== {target_label} ===")
    print(f"cosets={len(labels)} edges={E} faces={len(tri)} cusps={len(pot)}")
    print(out.stdout.strip(), flush=True)


if __name__ == "__main__":
    analyze_surface(80, [(3, 4, 0, 1), (11, -4, 1, 0)],
                    "N0=400->N'=80 | E=[0,-1,0,-3,2] (deg=16, deg/4=4, 2^4||80, isog_size=2)")
    analyze_surface(90, [(7, 4, 0, 1), (11, 2, 1, 0)],
                    "N0=450->N'=90 | E=[1,-1,0,-27,81] (deg=64, deg/4=16, 3^2||90, isog_size=4)")
    analyze_surface(110, [(3, 9, 0, 1), (7, 1, 0, 1)],
                    "N0=550->N'=110 | E=[1,-1,1,-15,87] (deg=176, deg/4=44, 2||110, singleton)")
    analyze_surface(140, [(3, 9, 0, 1)],
                    "N0=700->N'=140 | E=[0,0,0,-40,100] (deg=144, deg/4=36, 2^2||140 IV*, singleton)")
