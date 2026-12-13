"""Enumerate the symmetric matrices in Note 32 and check its two triples with PARI/GP."""
import ast
from fractions import Fraction
from itertools import combinations, product
from math import prod
import os
import subprocess


def rank(rows):
    """Gaussian elimination over F_2 on rows stored as bit vectors."""
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def dot(a, b):
    return (a & b).bit_count() % 2


def matvec(rows, v):
    return sum(dot(row, v) << i for i, row in enumerate(rows))


def laplacian(k, edge_bits):
    rows = [0] * k
    for (i, j), bit in zip(combinations(range(k), 2), edge_bits, strict=True):
        if bit:
            edge = (1 << i) | (1 << j)
            rows[i] ^= edge
            rows[j] ^= edge
    return rows


def vertex_matrix(vertices, pairing):
    return [sum((1 if i == j else pairing(a, b)) << j for j, b in enumerate(vertices))
            for i, a in enumerate(vertices)]


def h(n):
    return prod((1 - Fraction(1, 2 ** (2*j - 1)) for j in range(1, (n + 1)//2 + 1)), start=Fraction(1))


def check_finite_laws():
    for k in range(1, 6):
        edges = k * (k - 1) // 2
        graphs = [laplacian(k, bits) for bits in product(range(2), repeat=edges)]
        count = 0
        for graph in graphs:
            for diagonal in range(1 << k):
                rows = [row ^ (((diagonal >> i) & 1) << i) for i, row in enumerate(graph)]
                count += rank(rows) == k
        assert Fraction(count, len(graphs) * 2**k) == h(k)

        if k > 4:
            continue
        for alternating in (False, True):
            def pairing(a, b):
                if alternating:
                    b = (b >> 1) | ((b & 1) << 1)
                return dot(a, b)

            total = 0
            for vertices in product(range(4), repeat=k):
                rows = vertex_matrix(vertices, pairing)
                passing = sum(rank([a ^ b for a, b in zip(rows, graph)]) == k for graph in graphs)
                fixed = h(k - 1) if k % 2 else h(k - 2) * bool(matvec(rows, 2**k - 1))
                assert Fraction(passing, len(graphs)) == fixed
                total += passing
            average = h(k - 1) if k % 2 else h(k - 2) * (1 - Fraction(3, 4 * 2**(k - 1)))
            assert Fraction(total, 4**k * len(graphs)) == average
    print("Symmetric counts through dimension 5 and all fixed vertex/edge counts through k=4 passed.")


def legendre_bit(value, p):
    residue = pow(value % p, (p - 1)//2, p)
    assert residue in (1, p - 1)
    return int(residue != 1)


def check_benchmark_triples():
    d, z = 71065, 377
    primes = [5, 61, 233]
    redei = [sum(legendre_bit(2*d//p if p == s else s, p) << j for j, s in enumerate(primes))
             for p in primes]
    lifts = {matvec(redei, v): v for v in range(8)}

    def pairing(a, b):
        return dot(a, lifts[b])

    for triple, expected in [((373, 1637, 2053), [3, 5]), ((373, 2609, 3389), [1, 1])]:
        vertices = []
        for q in triple:
            assert q % 4 == 1 and not any(legendre_bit(c, q) for c in (2*d, 13, 29, -47*206))
            a = sum(legendre_bit(q, p) << i for i, p in enumerate(primes))
            theta = next(t for t in range(q) if (t*t - 2*d) % q == 0)
            quartic = legendre_bit(-47*d*(theta - 2*d), q)
            assert a in lifts and quartic ^ pairing(a, a) == 1
            vertices.append(a)
        base = vertex_matrix(vertices, pairing)
        graph = laplacian(3, [legendre_bit(a, b) for a, b in combinations(triple, 2)])
        residual = [a ^ b for a, b in zip(base, graph)]
        assert rank(residual) == (3 if expected[0] == 1 else 1)

        gp = (f"my(d={d},z={z},u={prod(triple)});"
              "print(vector(2,i,my(m=[-47,206][i]*u,A=4*d^2*m,B=2*d^3*z^2*m^2);"
              "[#ell2cover(ellinit([0,A,0,B,0])),#ell2cover(ellinit([0,-2*A,0,A^2-4*B,0]))]));")
        result = subprocess.run([os.environ.get("GP", "gp"), "-fq"], input=gp, text=True,
                                capture_output=True, check=True)
        assert not result.stderr.strip(), result.stderr
        dimensions = ast.literal_eval(result.stdout.strip())
        assert dimensions == [expected, expected]
        print(f"b=1 primes {triple}, residual rank {rank(residual)}, (E,E') dimensions {dimensions}")


if __name__ == "__main__":
    check_finite_laws()
    check_benchmark_triples()
    print("PASS")
