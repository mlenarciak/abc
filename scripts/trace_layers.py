"""Independent exact arithmetic spot checks for the layer construction in Paper 16.

Small examples illustrate the ingredients.  The analytic lemma uses an
asymptotic dimension argument and does not rely on these examples.
"""
from collections import Counter
from itertools import product, combinations
from math import comb, prod


def rank(rows, p):
    pivots = {}
    for row in rows:
        a = {i:x % p for i,x in enumerate(row) if x % p}
        while a:
            i = min(a)
            if i not in pivots:
                h = pow(a[i], -1, p)
                pivots[i] = {j:x*h % p for j,x in a.items()}
                break
            h = a[i]
            for j,x in pivots[i].items():
                v = (a.get(j,0) - h*x) % p
                if v:
                    a[j] = v
                else:
                    a.pop(j, None)
    return len(pivots)


def layer(r,m,s):
    if not 0 <= s <= r*(m-1):
        return
    if r == 1:
        yield (s,)
    else:
        for i in range(max(0,s-(r-1)*(m-1)), min(m,s+1)):
            for rem in layer(r-1,m,s-i):
                yield (i,*rem)


def hilbert(r,m,s):
    return sum((-1)**i * comb(r,i) * comb(s-i*m+r-1,r-1)
               for i in range(min(r,s//m)+1))


def spincheck(r,m,P,p=241):
    assert (p-1)%P == 0 and r%P == 0
    zeta = next(x for x in range(2,p) if pow(x,P,p)==1 and
                all(pow(x,i,p)!=1 for i in range(1,P)))
    def step(v,up,j,block=None):
        out = Counter()
        for t,amt in v.items():
            for i,a in enumerate(t):
                if block is not None and i%P != block:
                    continue
                sign = 1 if up else -1
                if not 0 <= a+sign < m:
                    continue
                w = t[:i]+(a+sign,)+t[i+1:]
                out[w] += amt * pow(zeta,sign*j*i,p) * (1 if up else a*(m-a))
        return out
    def verify_zero(v):
        assert all(x%p == 0 for x in v.values())
    for t in product(range(m), repeat=r):
        b = {t:1}
        comm = step(step(b,True,0),False,0)
        comm.subtract(step(step(b,False,0),True,0))
        comm[t] -= r*(m-1)-2*sum(t)
        verify_zero(comm)
        fourier = Counter()
        for j in range(P):
            fourier.update(step(step(b,False,j),True,j))
            d = step(step(b,False,0,j),True,0,j)
            for w,x in d.items():
                fourier[w] -= P*x
        verify_zero(fourier)
    print(f"spin commutator and group Parseval for {r=}, {m=}, {P=}, dim={m**r}")


def confluent(P,A,L,p=241):
    zeta = next(x for x in range(2,p) if pow(x,P,p)==1 and
                all(pow(x,i,p)!=1 for i in range(1,P)))
    count = 0
    for J in combinations(range(P),L):
        for c in range(P):
            rows = ([pow(zeta,w*j,p) * ((w+c)%P)**a for w in range(P)]
                    for j in J for a in range(A+1))
            assert rank(rows,p) == (A+1)*L
            count += 1
    print(f"confluent full rank for {P=}, {A=}, {L=}, {count} systems")


def gridrank(r,m,P,s,degs,p=241,shifts=None,q=1,expected=None):
    y = list(layer(r,m*q,s))
    target = sum(hilbert(r,m*q,d) for d in degs)
    result = []
    for c in (range(P) if shifts is None else shifts):
        x = [-((c + sum((i%P)*v for i,v in enumerate(t)))//(P*q)) for t in y]
        def rows():
            for a,d in enumerate(degs):
                for k in layer(r,m*q,d):
                    yield [z**a*prod(comb(v,l) for v,l in zip(t,k))
                           for t,z in zip(y,x)]
        result.append(rank(rows(),p))
    print(f"layer {r=}, {m=}, {P=}, {q=}, {s=}, {degs=}, {target=}, ranks {result}")
    assert result == ([target]*len(result) if expected is None else expected)


def lucas_counts(r,m,H,C,W,q):
    assert C <= H <= r*(m-1)//2
    blocks = Counter(sum(b)//q for b in product(range(q),repeat=r-1))
    for a in range((C-1)//W+1):
        left = sum(count*hilbert(r,m,C-W*a-1-h) for h,count in blocks.items())
        right = hilbert(r,m*q,(C-W*a)*q-1)
        assert left == right
    print(f"Lucas triangular counts {r=}, {m=}, {H=}, {C=}, {W=}, {q=}")


if __name__ == "__main__":
    spincheck(6,3,3)
    spincheck(10,2,5)
    confluent(12,2,3)
    # Negative control. Small dimension need not give the asymptotic rank.
    gridrank(10,2,5,5,[2,2],expected=[90,90,84,90,90])
    gridrank(10,2,5,5,[2,1])
    gridrank(6,3,3,6,[2,2])
    for q in (2,3,5,7,11):
        lucas_counts(6,3,6,5,2,q)
    gridrank(6,2,3,8,[5,2],shifts=[0],q=3)
    print("PASS")
