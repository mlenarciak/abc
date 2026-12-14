"""Finite exact comparison of collision tests and opposite ranks (Python 3.10+)."""
from functools import lru_cache

from check_mixed import inverse, lengths, terms, multiply, add, good


def test(p, a):
    r, s, c, b = a
    return (not c or r < p*p) and (not b or r+2*p*s+3*p**2*(r//p**2) < 2*p**3)


def collide(p, a):
    r,s,c,b = a
    if c and r >= p*p:
        return r-p*p,s+2*p,c-1,b
    x = min(p,r//p**2)
    d = max(0,p*p-s-2*p*x)
    return r-p*p*x-2*p*d,s+2*p*x+d-p*p,c+2*p-x,b-1


def collisions(p, cap):
    # The generator sorts tuples from the rightmost slot. Thus at the
    # present tuple the dictionary contains exactly all smaller tuples
    # up to the cap, enough for every possible collision.
    best = {}
    count = drops = additional = 0
    prev = None
    for a in terms(cap,(1,p,p*p,p**3)):
        w,A = lengths(p,a)
        if prev is not None and a[::-1] <= prev:
            raise ArithmeticError(("order",a))
        prev = a[::-1]
        ok = test(p,a)
        if ok != (best.get(A,cap+1) > w):
            raise ArithmeticError(("collision classification",p,a,w,A))
        if not ok:
            f = collide(p,a)
            u,B = lengths(p,f)
            if min(f) < 0 or f[::-1] >= a[::-1] or u>w or B != A:
                raise ArithmeticError(("construction",p,a,f))
            drops += 1
        elif not good(p,a):
            additional += 1
        count += 1
        best[A] = min(w,best.get(A,w))
    return count,drops,additional


def ranks(p, cap):
    # Elimination rows are ordered by opposite weight from the largest.
    # After all strictly earlier columns, the new pivot computes exactly
    # the least degree compatible with its leading exponent at cap n.
    weights = (1,p,p**2,p**3)
    V = inverse(p,4)

    @lru_cache(None)
    def change(a):
        if not any(a):
            return {(0,)*4:1}
        j = next(i for i, x in enumerate(a) if x)
        f = tuple(x - int(i == j) for i, x in enumerate(a))
        return multiply(V[j], change(f), p)

    @lru_cache(None)
    def row(e):
        return lengths(p, e)[0], e

    count = forced = additional = 0
    for n in range(1, cap+1):
        pivots = {}
        for a in terms(n, weights):
            v = change(a)
            while v:
                key = max(v, key=row)
                if key not in pivots:
                    c = pow(v[key],-1,p)
                    pivots[key] = {b:u*c % p for b,u in v.items()}
                    m = row(key)[0]
                    break
                v = add(v, pivots[key], p, -v[key])
            else:
                raise ArithmeticError(("singular inverse",p,a))
            count += 1
            w,A = lengths(p,a)
            if test(p,a):
                if min(n,m) < w or n+m < w+A:
                    raise ArithmeticError(("necessity",p,a,n,m,w,A))
                if not good(p,a):
                    additional += 1
            elif w==n:
                forced += 1
                if m >= A:
                    raise ArithmeticError(("sufficiency",p,a,n,m,w,A))
    return count,forced,additional


def examples():
    a,f = (6,8,0,1),(0,0,6,0)
    if test(3,a) or collide(3,a) != f or lengths(3,a) != (57,162) or lengths(3,f) != (54,162):
        raise ArithmeticError("characteristic three")
    a,e = (35,46,0,1),(0,0,14,0)
    if not test(7,a) or lengths(7,a) != (700,2051) or lengths(7,e) != (686,2058):
        raise ArithmeticError("characteristic seven")


def main():
    examples()
    print("test      p   cap   instances  collisions  extra positive")
    totals = []
    for fn, pairs in [(collisions,[(2,48),(3,99),(5,300),(7,740)]),
                      (ranks,[(2,28),(3,57)])]:
        total = [0]*3
        for p,cap in pairs:
            count = fn(p,cap)
            total = [a+b for a,b in zip(total,count)]
            print(f"{fn.__name__:<10}{p:2d} {cap:5d} {count[0]:11d} {count[1]:11d} {count[2]:15d}",flush=True)
        totals.append(total)
    print("PASS", *totals)


if __name__ == "__main__":
    main()
