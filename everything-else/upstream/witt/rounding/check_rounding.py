"""Finite checks for the exact rounding criterion, using ordinary coordinates.

All arithmetic is integral or over the prime field. The Witt inverse comes
from the independent ghost computation in the parent directory.
"""

from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from check_witt import add, inverse, multiply, terms, unit


def test(p, h, cap):
    r = h + 1
    V = inverse(p, r)
    W = tuple(p**j for j in range(r))

    @lru_cache(maxsize=None)
    def weight(e):
        return sum(a*b for a, b in zip(e, W))

    def cost(e):
        return sum((i+1)*a*b for i, (a, b) in enumerate(zip(e, W)))

    @lru_cache(maxsize=None)
    def change(e):
        if not any(e):
            return {(0,)*r: 1}
        j = next(j for j, a in enumerate(e) if a)
        return multiply(V[j], change(e[:j] + (e[j]-1,) + e[j+1:]), p)

    def highest(A):
        return max(A, key=lambda a: (weight(a), a))

    def check_pair(n, m, d, j):
        r0, k = d[0] % p, d[h]
        minimum = p**h * k + r0
        if n < minimum or m < minimum:
            raise ArithmeticError(("residue", n, m, d))
        return ((n-r0)//p**j + (m-r0)//p**j >= (h+2)*p**(h-j)*k)

    # Every echelon vector comes with its full preimage. Its ordinary
    # degree is the column's original weight n, since only earlier columns
    # were used. Its opposite degree m is the pivot's weight. Every pair of
    # cutoffs is spanned by the vectors with n,m within those cutoffs:
    # in a sum, the largest input and largest output pivots cannot cancel.
    # It therefore suffices to check a monotone bound on these vectors.
    safe = [j for j in range(1, h+1) if j <= p**(h-j)]
    pivots = {}
    counts = [0, 0, 0, 0]
    for e in sorted(terms(cap, W), key=lambda a: (weight(a), a)):
        n = weight(e)
        source, image = {e: 1}, change(e)
        if weight(highest(image)) != cost(e):
            raise ArithmeticError(("inversion", e))
        while image:
            a = highest(image)
            if a not in pivots:
                break
            u, v = pivots[a]
            c = -image[a]*pow(v[a], -1, p) % p
            source = add(source, u, p, c)
            image = add(image, v, p, c)
        if not image or highest(source) != e:
            raise ArithmeticError(("pivot", e))
        m = weight(a)
        pivots[a] = (source, image)
        counts[0] += 1
        for d in source:
            if d[h]:
                counts[1] += 1
                counts[2] += int(d[0] % p != 0)
                for j in safe:
                    if not check_pair(n, m, d, j):
                        raise ArithmeticError(("bound", p, h, j, d, n, m))

    # Construct and invert an actual two-term witness for each excluded
    # j. Its lower monomial uses the recurrence of the paper. We compute
    # the coefficient ratio directly from the two leading terms.
    top = unit(r, h)
    for j in range(1, h+1):
        q = p**(h-j)
        if q >= j:
            continue
        shape = [0]*r
        for ell in range(2, q+2):
            shape[ell-1] += 1
            shape[ell-2] += (p-2)*p
        d = [v*p**(j-q-1) for v in shape]
        d[h-1] += p
        d = tuple(d)
        n = max(weight(d), weight(top))
        if not (n < p**h+p**j and cost(d) == cost(top)):
            raise ArithmeticError(("cost", p, h, j, d))
        A, B = change(top), change(d)
        row = highest(A)
        if row != highest(B):
            raise ArithmeticError(("highest", p, h, j, d))
        image = add(A, B, p, -A[row]*pow(B[row], -1, p))
        m = weight(highest(image))
        if check_pair(n, m, top, j):
            raise ArithmeticError(("witness", p, h, j, n, m))
        counts[3] += 1
    return counts


def main():
    cases = [(2, 1, 21), (2, 2, 33), (2, 3, 32), (2, 4, 33), (2, 5, 37),
             (3, 2, 40), (3, 3, 49), (5, 2, 53), (7, 2, 62)]
    total = [0, 0, 0, 0]
    print("p  h  cap  max j  columns  top terms  nonzero residue  witnesses")
    for p, h, cap in cases:
        counts = test(p, h, cap)
        cut = max(j for j in range(1, h+1) if j <= p**(h-j))
        print(f"{p}  {h}  {cap:3d}  {cut:5d}  {counts[0]:7d}  {counts[1]:9d}"
              f"  {counts[2]:15d}  {counts[3]:9d}", flush=True)
        total = [a+b for a, b in zip(total, counts)]
    print("PASS", *total)


if __name__ == "__main__":
    main()
