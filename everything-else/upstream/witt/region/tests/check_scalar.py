"""Find scalar separation minima by exact elimination over prime fields.

Input variables are Z_0^p,Z_1,...,Z_h and the weights here are divided
by p. The target exponent D in this file denotes t p^(h-1), so the
original polynomial is Z_0^(pD). Ghost inversion is computed afresh.
"""
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from check_witt import inverse


def test(p, h, stop):
    X = inverse(p, h+1)
    weights = (1,) + tuple(p**j for j in range(h))
    L = (h+1)*16
    K = p**(h-1)
    assert max(stop, (h+1)*K)*(h+1) < 65536

    def normalize(e):
        assert e[0] % p == 0
        return (e[0]//p,) + e[1:]

    def pack(e):
        w = sum(t*c for t, c in zip(e, weights))
        return sum(t << 16*j for j, t in enumerate(e)) + (w << L)

    # Every monomial of a positive slot is in the chosen coordinates.
    # The pth power of slot zero is its ordinary Frobenius.
    V = [{pack(e): v for e, v in X[0].items()}] + [
        {pack(normalize(e)): v for e, v in x.items()} for x in X[1:]]
    for j, v in enumerate(V):
        assert max(a >> L for a in v) <= (h+1)*weights[j]

    @lru_cache(maxsize=3000)
    def image(n):
        if not n:
            return {0: 1}
        i = 0
        while not ((n >> 16*i) & 65535):
            i += 1
        other = image(n - (1 << 16*i))
        result = {}
        for e, w in V[i].items():
            for x, v in other.items():
                y = (result.get(e+x, 0) + w*v) % p
                if y:
                    result[e+x] = y
                else:
                    result.pop(e+x, None)
        return result

    def terms(n, j):
        if j == 0:
            yield n
        else:
            for t in range(n // weights[j]+1):
                for v in terms(n - t*weights[j], j-1):
                    yield v + (t << 16*j)

    # Reduce the target against all columns of first weight <= n.
    # A nonzero remainder has an uncancellable highest term. Its weight
    # is the least possible degree on the other side.
    pivots = {}

    def reduce(n):
        column = dict(image(n))
        while column:
            a = max(column)
            if a not in pivots:
                break
            c = column[a]
            for x, v in pivots[a].items():
                y = (column.get(x, 0)-c*v) % p
                if y:
                    column[x] = y
                else:
                    column.pop(x, None)
        return column

    def F(j):
        return sum((p*j // p**i)*p**i for i in range(h+1))//p

    total = cert = save = 0
    for n in range(stop+1):
        for e in terms(n, h):
            column = reduce(e)
            assert column
            a = max(column)
            c = pow(column[a], -1, p)
            pivots[a] = {x: v*c % p for x, v in column.items()}
        for t in range(1, h+2):
            D = t*K
            if n >= D:
                continue
            total += 1
            m = max(reduce(D)) >> L
            J = max(j for j in range(n+1) if comb(n, j) % p and F(j) < D)
            pred = D+J-n
            assert m <= pred
            if comb(t-1, n//K) % p:
                cert += 1
                assert m == pred
            if pred > m:
                save += 1
            if n == K and t == h+1:
                assert m == h*K-(K//p if h % p == 0 else 0)
                print("endpoint", p, h, "q", p*n, "v", p*m, "grid", p*pred,
                      flush=True)
    print("case", p, h, "through", stop, "columns", len(pivots),
          "targets", total, "certified", cert, "improved", save, flush=True)
    return len(pivots), total, cert, save


def lucas():
    count = 0
    for p in (2, 3, 5, 7):
        for h in range(1, 7):
            P = p**h
            if P > 500:
                continue
            for t in range(1, h+2):
                D = t*P
                for a in range(t):
                    for low in range(min(P, 18)):
                        q = a*P + low
                        for j in range(low+1):
                            v = (-1)**(q-j)*comb(D-j-1, q-j)
                            w = (-1)**a*comb(t-1, a)*comb(low, j)
                            assert (v-w) % p == 0
                            count += 1
    print("PASS binomial comparisons", count, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cases = [(2, 1, 1), (2, 2, 5), (2, 3, 15), (3, 1, 1), (3, 2, 8),
             (5, 2, 14), (7, 2, 20), (3, 3, 24), (2, 4, 17)]
    lucas()
    rows = [test(*row) for row in cases]
    print("PASS columns targets certified improved", *map(sum, zip(*rows)))
