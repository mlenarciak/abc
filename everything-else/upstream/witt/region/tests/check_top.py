"""Degree minima at length six by exact sparse elimination over F_2.

Use Z_0^2,Z_1,...,Z_4 as the input coordinates. Their weights divided
by two are 1,1,2,4,8. Ghost inversion is computed independently of the
degree formula; no Lean code, Lean data or precomputed inverse is read.
"""
from functools import lru_cache

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from check_witt import inverse


def minimum(p, h, k, n):
    """Minimum opposite degree, with both degrees divided by p and r=0."""
    H = p**(h-1)

    def cut(j):
        return sum((p*j // p**i) * p**i for i in range(h)) < p**h

    def digits(j):
        return all((j // p**i) % p <= (n // p**i) % p for i in range(h-1))

    phi = max(j for j in range(H) if digits(j) and cut(j))
    return max(H*k, (h+2)*H*k + phi - n)


def eliminate(h, cap):
    # Each exponent needs one byte. Bits above the exponents store the
    # weight, so choosing the largest key selects a leading term.
    assert (h+1)*cap < 256
    X = inverse(2, h+1)
    weights = (1,) + tuple(2**j for j in range(h))
    high = 8*(h+1)

    def normalize(e):
        assert e[0] % 2 == 0
        return (e[0]//2,) + e[1:]

    def pack(e):
        w = sum(t*c for t, c in zip(e, weights))
        return sum(t << 8*j for j, t in enumerate(e)) + (w << high)

    # In characteristic two, the inverse fixes the square of slot zero.
    V = [{pack(e) for e in X[0]}] + [
        {pack(normalize(e)) for e in x} for x in X[1:]]
    for j, v in enumerate(V):
        assert max(a >> high for a in v) <= (h+1)*weights[j]

    @lru_cache(maxsize=6000)
    def image(n):
        if not n:
            return frozenset([0])
        i = 0
        while not ((n >> 8*i) & 255):
            i += 1
        other = image(n - (1 << 8*i))
        result = set()
        for e in V[i]:
            result.symmetric_difference_update(e+x for x in other)
        return frozenset(result)

    def terms(n, j):
        if j == 0:
            yield n
        else:
            for t in range(n // weights[j]+1):
                for v in terms(n - t*weights[j], j-1):
                    yield v + (t << 8*j)

    # Distinct output pivots imply that the largest output weight in
    # any nonzero combination persists. Carry all source terms involving
    # the last coordinate. At each step the smallest observed opposite
    # degree of a column retaining a designated term is therefore exact.
    pivots = {}
    any_k = {}
    pure_k = {}
    count = 0
    for n in range(cap+1):
        for e in terms(n, h):
            column = set(image(e))
            source = {e} if e >> 8*h else set()
            while column:
                a = max(column)
                if a not in pivots:
                    break
                C, S = pivots[a]
                column ^= C
                source ^= S
            assert column, (h, n, e)
            pivots[a] = column, source
            m = a >> high
            for t in source:
                k = t >> 8*h
                any_k[k] = min(any_k.get(k, m), m)
                if t == k << 8*h:
                    pure_k[k] = min(pure_k.get(k, m), m)
        if n >= weights[-1]:
            result = []
            for k in range(1, n // weights[-1]+1):
                assert any_k[k] == pure_k[k] == minimum(2, h, k, n)
                result.append((k, any_k[k]))
                count += 1
            print(n, len(pivots), result, flush=True)
    return count, len(pivots)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable exact checks")
    print("N, pivots, (k, minimum M)")
    count, columns = eliminate(4, 24)
    print("PASS", count, "minima,", columns, "columns")
    for p, h, n, m in [(2, 9, 592, 5104), (13, 4, 36335, 142298),
                       (3, 8, 7614, 58806)]:
        assert p*minimum(p, h, 1, n//p) == m
        print("PASS arithmetic", p, h, n, m)
