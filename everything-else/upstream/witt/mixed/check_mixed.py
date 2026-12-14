"""Independent exact tests for inverse principal Witt coordinates (Python 3.10+)."""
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



def cut_sums(p, e):
    weight = carry = 0
    sums = []
    for j, exponent in enumerate(e):
        sums.append(carry)
        base = p**j
        carry += (weight // base) * base
        weight += exponent * base
    return tuple(sums)


def good(p, e):
    return all(not d or c < p**i for i, (d, c) in enumerate(zip(e, cut_sums(p, e))))


def lengths(p, e):
    w = sum(q*p**j for j, q in enumerate(e))
    a = sum(q*(j+1)*p**j for j, q in enumerate(e))
    return w, a


def rank_tests(p, r, cap):
    # For each n insert columns in increasing order of allowed leading tuple.
    # Row reduction starts with the largest opposite weight. If it stops at
    # a new pivot, that weight is the least possible m for this leading tuple.
    weights = [p**j for j in range(r)]
    V = inverse(p, r)
    one = {(0,)*r: 1}

    @lru_cache(None)
    def change(e):
        if not any(e):
            return one
        j = next(i for i, x in enumerate(e) if x)
        f = tuple(x - int(i == j) for i, x in enumerate(e))
        return multiply(V[j], change(f), p)

    @lru_cache(None)
    def row(e):
        return lengths(p, e)[0], e

    counts = [0, 0, 0]
    for n in range(1, cap+1):
        pivots = {}
        for e in sorted(terms(n, weights), key=lambda x: x[::-1]):
            v = change(e)
            while v:
                a = max(v, key=row)
                if a not in pivots:
                    c = pow(v[a], -1, p)
                    pivots[a] = {b: u*c % p for b, u in v.items()}
                    m = row(a)[0]
                    break
                v = add(v, pivots[a], p, -v[a])
            else:
                raise ArithmeticError(("singular inverse",p,r,e))
            counts[0] += 1
            for j in range(r):
                z = (0,)*j + e[j:]
                if good(p,z):
                    w,A = lengths(p,z)
                    if min(n,m) < w or n+m < w+A:
                        raise ArithmeticError(("bound",p,r,e,z,n,m))
                    counts[1] += 1
            if r >= 3 and e[-1] and e[-3] >= p*p and n == lengths(p,e)[0]:
                if m >= lengths(p,e)[1]:
                    raise ArithmeticError(("collision",p,r,e,n,m))
                counts[2] += 1
    return counts


def main():
    if lengths(3, (0,0,8,2,1)) != (207,837):
        raise ArithmeticError("three-slot example")
    a = (2,3,0,1)
    if lengths(2, a) != (16,46) or cut_sums(2,a)[3] != 10 or good(2,a):
        raise ArithmeticError("four-slot example")
    for e in terms(16,[1,2,4,8]):
        w,A = lengths(2,e)
        if e != a and e[::-1] <= a[::-1] and w%2 == 0:
            if (w,A) == (16,46) or (w < 16 and A >= 46):
                raise ArithmeticError(("four-slot obstruction",e))
    print("p  slots  n cap    columns   prefix bounds   forced drops")
    total = [0,0,0]
    for p,r,n in [(2,3,23),(2,4,27),(2,5,24),(3,3,29),(3,4,33),(5,3,51)]:
        counts = rank_tests(p,r,n)
        print(f"{p}  {r:5d}  {n:5d}    {counts[0]:7d}   {counts[1]:13d}   {counts[2]:12d}",flush=True)
        total = [a+b for a,b in zip(total,counts)]
    print("PASS",*total)


if __name__ == "__main__":
    main()
