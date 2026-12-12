"""Exact finite controls for simultaneous approximation and movable moduli.
Python 3 standard library. The asymptotic Subspace Theorem is a proof input.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb, gcd


def add(x, y):
    return tuple(i + j for i, j in zip(x, y))


def wt(x, w):
    return sum(i * j for i, j in zip(x, w))


def translate(P, a):
    return {add(e, a): z for e, z in P.items()}


def multiply(P, U):
    out = {}
    for a, z in P.items():
        for b, y in U.items():
            n = add(a, b)
            out[n] = out.get(n, 0) + z * y
    return {a: z for a, z in out.items() if z}


def power(P, d):
    out = {(0, 0): 1}
    for _ in range(d):
        out = multiply(out, P)
    return out


def reduce_monic(P, G, order, J):
    # Dense quotient E[X,Y]/G with leading term chosen by order.
    # G is monic in the leading term and all exponents lie in a fixed box.
    top = max(G, key=order)
    assert G[top] == 1
    side = J - max(max(e) for e in G)
    V = P.copy()
    todo = {e for e in V if all(0 <= a - b <= side for a, b in zip(e, top))}
    while todo:
        a = max(todo, key=order)
        todo.remove(a)
        z = V.get(a, 0)
        if not z:
            continue
        shift = tuple(x - y for x, y in zip(a, top))
        for b, v in translate(G, shift).items():
            V[b] = V.get(b, 0) - z * v
            if V[b] and all(0 <= x - y <= side for x, y in zip(b, top)):
                todo.add(b)
        assert not V[a]
    return {a: z for a, z in V.items() if z}


def rank(rows):
    echelon = {}
    for row in rows:
        V = row.copy()
        while V:
            p = min(V)
            if p not in echelon:
                echelon[p] = V
                break
            U = echelon[p]
            V1 = {
                a: U[p] * V.get(a, 0) - V[p] * U.get(a, 0) for a in V.keys() | U.keys()
            }
            den = gcd(*V1.values())
            V = {a: z // den for a, z in V1.items() if z}
    return len(echelon)


def box_checks():
    F = {(0, 0): 1, (2, 0): 169}
    G = {(0, 0): 1, (1, 0): 1, (0, 1): 1}
    C = {(1, 0): 1, (0, 1): -1}
    places = [(3, 2), (-3, 0), (0, -2)]
    width = sum(max(wt(e, w) for e in G) for w in places)
    assert width == 3
    tested = 0
    for d in (1, 2, 3):
        for a in range(d + 1):
            rows = {}
            for j in range(d + 1):
                u = max(0, (a - j + 1) // 2)
                for i in range(min(j + 1, d)):
                    P = multiply(power(F, u), power(C, j - i))
                    rows[j, i] = {e: z * comb(j, i) for e, z in P.items()}
            for N in (d, d + 1):
                J = N + d + 1
                ranks = []
                retained = 0
                for w in places:

                    def order(e, w=w):
                        return (wt(e, w), e)

                    jets = []
                    for j in range(d + 1):
                        for beta in product(range(N + 1), repeat=2):
                            V = {}
                            for i in range(min(j + 1, d)):
                                P = translate(rows[j, i], beta)
                                assert max(max(e) for e in P) <= J
                                R = reduce_monic(P, power(G, d - i), order, J)
                                if R:
                                    assert max(map(order, R)) <= max(map(order, P))
                                V.update({(i, e): z for e, z in R.items()})
                            jets.append(V)
                    ranks.append(rank(jets))
                    for k in range(1, d + 1):
                        top = max(power(G, k), key=order)
                        deleted = {
                            add(top, b) for b in product(range(J + 1 - k), repeat=2)
                        }
                        retained += sum(
                            wt(e, w)
                            for e in product(range(J + 1), repeat=2)
                            if e not in deleted
                        )
                assert retained == -width * sum(
                    k * (J + 1 - k) ** 2 for k in range(1, d + 1)
                )
                assert len(set(ranks)) == 1, ranks
                hi = sum((J + 1) ** 2 - (J + 1 - k) ** 2 for k in range(1, d + 1))
                # Upper triangular first d input blocks already give this rank.
                lo = sum((N + 1) ** 2 - (N + 1 - k) ** 2 for k in range(1, d + 1))
                assert lo <= ranks[0] <= hi
                tested += 1
    return tested


def exact_rows():
    count = 0
    for p, m, t, M in product(range(2, 5), range(1, 4), range(-1, 2), range(1, 5)):
        F = p * p * m
        C = p - M * t
        for a, b in product(range(5), repeat=2):
            for j in range(-a, b + 1):
                u = max(0, (1 - j) // 2)
                z = F**u * Q(p) ** j
                assert z.denominator == 1
                y = F**u * Q(p - C) ** (a + j) / p**a
                expand = sum(
                    F**u * Q(p) ** (r - a) * comb(a + j, r) * (-C) ** (a + j - r)
                    for r in range(a + j + 1)
                )
                assert y == expand
                count += 1
    return count


def pressure():
    count = 0
    for d in range(1, 151):
        for a in range(d + 1):
            b = d - a
            s = Q(a, d)
            cost = 2 * ((a + 1) ** 2 // 4) - s * a * (a + 1) / 2 + s * b * (b + 1) / 2
            normalized = 2 * cost / (d * (d + 1))
            assert s * (1 - s) <= normalized <= s * (1 - s) + Q(3, d)
            if s >= Q(3, 4):
                assert max(s / 2, 2 * (1 - s)) + Q(1, 16) <= s * s
            count += 1
    return count


if __name__ == "__main__":
    print("PASS exact Taylor quotient rank and signed weight", box_checks())
    print("PASS triangular translates and pole integrality", exact_rows())
    print("PASS normalized losses and shift margin", pressure())
