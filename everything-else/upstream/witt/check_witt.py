"""Cross-check both Witt degree bounds by ghost inversion and exact ranks.

Polynomials are sparse dictionaries on ordinary coordinates U_1,...,U_{s-1}.
Weights in the rank computations are divided by p. Only the standard library
is used. No data from the Lean proof or precomputed inverse is read.
"""
from functools import lru_cache


def add(A, B, q, scale=1):
    C = A.copy()
    for e, v in B.items():
        w = (C.get(e, 0) + v * scale) % q
        if w:
            C[e] = w
        else:
            C.pop(e, None)
    return C


def multiply(A, B, q):
    out = {}
    for a, va in A.items():
        for b, vb in B.items():
            e = tuple(x+y for x, y in zip(a, b))
            out[e] = (out.get(e, 0) + va*vb) % q
    return {e: v for e, v in out.items() if v}


def power(A, n, q, one):
    P = one
    while n:
        if n & 1:
            P = multiply(P, A, q)
        n //= 2
        if n:
            A = multiply(A, A, q)
    return P


def unit(r, j):
    return tuple(int(i == j) for i in range(r))


def inverse(p, r):
    # To extract coordinate j of the inverse, the ghost polynomial need
    # only be known mod p^(j+1). Every previous coordinate k is multiplied
    # by p^k after raising it to p^(j-k), so any lift mod p suffices.
    one = {(0,)*r: 1}
    V = []
    for j in range(1, r+1):
        q = p**(j+1)
        H = {tuple(p**(j-k) if i == k else 0 for i in range(1, r+1)): p**k
             for k in range(1, j+1)}
        # (1+H)^(-1) = 1 - H + H^2 - ... mod p^(j+1).
        J = one
        for _ in range(j):
            J = add(one, multiply(H, J, q), q, -1)
        if multiply(add(one, H, q), J, q) != one:
            raise ArithmeticError("ghost inverse")
        J = add(J, one, q, -1)
        for k, A in enumerate(V, start=1):
            J = add(J, power(A, p**(j-k), q, one), q, -p**k)
        if not all(v % p**j == 0 for v in J.values()):
            raise ArithmeticError("ghost division")
        V.append({e: v // p**j for e, v in J.items()})
    return V


def terms(cap, weights):
    if not weights:
        yield ()
        return
    for a in range(cap // weights[-1] + 1):
        for e in terms(cap-a*weights[-1], weights[:-1]):
            yield e + (a,)


def check(p, r, ks):
    one = {(0,)*r: 1}
    W = tuple(p**j for j in range(r))
    V = inverse(p, r)

    @lru_cache(maxsize=None)
    def weight(e):
        return sum(a*b for a, b in zip(e, W))

    @lru_cache(maxsize=None)
    def change(e):
        if not any(e):
            return one
        j = next(j for j, a in enumerate(e) if a)
        return multiply(V[j], change(e[:j] + (e[j]-1,) + e[j+1:]), p)

    def convert(A):
        out = {}
        for e, v in A.items():
            out = add(out, change(e), p, v)
        return out

    for j, A in enumerate(V):
        if convert(A) != {unit(r, j): 1}:
            raise ArithmeticError(("involution", p, r, j))
        if max(map(weight, A)) != (j+1)*p**j:
            raise ArithmeticError(("degree", p, r, j))
        if {e: v for e, v in A.items() if e[j]} != {unit(r, j): p-1}:
            raise ArithmeticError(("inverse slope", p, r, j))

    ranks = 0
    columns = 0
    top_columns = 0
    for k in ks:
        budget = (r+1)*W[-1]*k
        leading = (0,)*(r-1) + (k,)
        if weight(leading) + max(map(weight, change(leading))) != budget:
            raise ArithmeticError(("equality", p, r, k))
        # The inverse is triangular with top slope -1. It preserves top
        # exponent, so it suffices to search the case n <= m. The boundary
        # n+m=budget-1 dominates every smaller pair of budgets.
        for n in range(k*W[-1], (budget-1)//2 + 1):
            m = budget-1-n
            pivots = {}
            ranks += 1
            # Lower powers arrive before power k. Each power-k column
            # must add a pivot modulo the span of every earlier column.
            for e in terms(n, W):
                if e[-1] > k:
                    break
                columns += 1
                top_columns += int(e[-1] == k)
                v = {a: b for a, b in change(e).items() if weight(a) > m}
                while v:
                    a = max(v)
                    if a not in pivots:
                        c = pow(v[a], -1, p)
                        pivots[a] = {b: u*c % p for b, u in v.items()}
                        break
                    v = add(v, pivots[a], p, -v[a])
                if not v and e[-1] == k:
                    raise ArithmeticError(("bound", p, r, k, n, m, e))
    return ranks, columns, top_columns


def main():
    cases = [(2, 2, 8), (2, 3, 5), (2, 4, 2),
             (3, 2, 7), (3, 3, 2), (5, 2, 5), (5, 3, 1), (7, 2, 4)]
    total = [0, 0, 0]
    print("p  s  max k  rank tests  columns  top columns")
    for p, r, k in cases:
        counts = check(p, r, range(1, k+1))
        print(f"{p}  {r+1}  {k:5d}  {counts[0]:10d}  {counts[1]:7d}  {counts[2]:11d}",
              flush=True)
        total = [a+b for a, b in zip(total, counts)]
    print("PASS", *total)


if __name__ == "__main__":
    main()
