"""Independent exact-integer controls for the overlap estimates in Note 95. Python standard library."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt, lcm, log, prod
from random import Random


def numerator(r, s):
    return abs((-1 if r % 2 else 1)*169**max(0,r)*841**max(0,s)
               - 169**max(0,-r)*841**max(0,-s))


def pairs(j):
    for r in range(j+1):
        for s in range(-j,j+1):
            if (r or s>0) and max(r,abs(s))==j:
                yield r,s


def factors(n):
    q = 2
    while q*q<=n:
        if n%q == 0:
            yield q
            while n%q == 0:
                n //= q
        q = 3 if q==2 else q+2
    if n>1:
        yield n


def val(n,q):
    k = 0
    while n%q==0:
        k+=1
        n//=q
    return k


def basis(cols):
    pivots, rows = {}, set()
    for b,col in cols.items():
        v = set(col)
        while v:
            q = max(v)
            if q not in pivots:
                pivots[q] = v
                rows.add(b)
                break
            v ^= pivots[q]
    return rows


def divisor_test(exps, delta, shared):
    rng = Random(20261211)
    for k in range(10):
        E = list(exps)
        rng.shuffle(E)
        columns = {}
        divisors = {}
        for b in E:
            powers = {q:(rng.randrange(a+1) if k else a)
                      for q,a in shared[b].items()}
            divisors[b] = prod(q**a for q,a in powers.items())
            columns[b] = {q for q,a in powers.items() if a%2 and q>k}
        I = basis(columns)
        nonbasis = prod(prod(v) for b,v in columns.items() if b not in I)
        D = prod(divisors.values())//lcm(*divisors.values())
        assert delta%D==0 and D%nonbasis==0


def check(exps):
    E = tuple(sorted(set(exps)))
    H = E[-1]-E[0]
    F = {b:1 + 169*29**(2*b) for b in E}
    # Compute the ratio with no factorization.
    delta = prod(F.values()) // lcm(*F.values())
    overlaps = {b:1 for b in E}
    for b,c in combinations(E,2):
        g = gcd(F[b], F[c])
        overlaps[b] = lcm(overlaps[b],g)
        overlaps[c] = lcm(overlaps[c],g)
    assert delta*delta%prod(overlaps.values())==0
    # Factor only actual overlaps. Count each prime-power level separately.
    shared = {b:{q:val(F[b],q) for q in factors(overlaps[b])} for b in E}
    levels = defaultdict(list)
    for b,col in shared.items():
        for q,a in col.items():
            for k in range(1,a+1):
                levels[q,k].append(b)
    charges = Counter()
    witnesses = defaultdict(list)
    check_delta, check_overlap = 1,1
    for (q,k),incident in sorted(levels.items()):
        n = len(incident)
        if n<2:
            continue
        Q = q**k
        assert incident==[b for b in E if F[b]%Q==0]
        d = next(h for h in range(1,H+1) if pow(841,h,Q)==1)
        assert all((b-incident[0])%d==0 for b in incident)
        j,r,s = next((j,r,s) for j in range(1,isqrt(d)+1)
                     for r,s in pairs(j) if (s-incident[0]*r)%d==0)
        assert numerator(r,s)%Q==0
        assert n-1<=H//d<=H//(j*j)
        charges[q,k] = n-1
        witnesses[r,s].append(q)
        check_delta *= q**(n-1)
        check_overlap *= q**n
    assert (check_delta,check_overlap)==(delta,prod(overlaps.values()))
    for pair,qs in witnesses.items():
        assert numerator(*pair)%prod(qs)==0
    J = sum(j*j*(H//(j*j)) for j in range(1,isqrt(H)+1))
    # Compare exact powers for small bands. The shell checks and the
    # level assignments above suffice to prove the numerical inequality.
    if H<=300:
        assert delta<=377**(6*J)
    assert J<=H*isqrt(H)
    divisor_test(E,delta,shared)
    print(f'{E[0]:4}..{E[-1]:4}   t={len(E):3}   repeated levels={len(charges):3}'
          f'   log Delta={log(delta):9.3f}   upper={6*J*log(377):12.3f}'
          f'   max repeated k={max((k for q,k in charges),default=0)}')


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def rank_certificate(E):
    # Independent parity check by split residue fields. In F_l, l=1 mod 8,
    # i is a square. Include prime generators above 2,5,13,29.
    support = ((1,1),(2,1),(2,-1),(2,3),(2,-3),(5,2),(5,-2))
    E = tuple(E)
    target = len(support)+2*len(E)
    pivots = {}
    for q in range(17,200000,8):
        if not prime(q):
            continue
        i = next((pow(a,(q-1)//4,q) for a in range(2,q)
                  if pow(a,(q-1)//2,q)==q-1))
        assert i*i%q==q-1 and pow(i,(q-1)//2,q)==1
        U = [13*pow(29,b,q)%q for b in E]
        for j in (i,q-i):
            values = [(a+j*b)%q for a,b in support]
            values += [(x+sign*j)%q for x in U for sign in (-1,1)]
            if 0 in values:
                continue
            row = sum(1<<n for n,x in enumerate(values)
                      if pow(x,(q-1)//2,q)==q-1)
            while row:
                k = row.bit_length()-1
                if k not in pivots:
                    pivots[k] = row
                    break
                row ^= pivots[k]
            if len(pivots)==target:
                print(f'  b={E[0]}..{E[-1]}, t={len(E)}, signed rank + support={target},'
                      f' largest auxiliary prime={q}')
                return
    raise AssertionError((E,len(pivots),target))


if __name__=='__main__':
    for j in range(1,65):
        P = list(pairs(j))
        assert len(P)==4*j
        assert sum(abs(r) for r,s in P)==sum(abs(s) for r,s in P)==3*j*j
        assert prod(numerator(*p) for p in P)<=377**(6*j*j)
    print('Exact shell product checks for j=1..64 passed')
    for E in ((0,), (3,28), range(41), range(3,104), range(128,384),
              Random(13).sample(range(900,1156),42),
              [227+256*j for j in range(17)]):
        check(E)
    rank_certificate(range(256,512))
    rank_certificate(227+256*j for j in range(256))
