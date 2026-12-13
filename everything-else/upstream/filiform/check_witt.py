#!/usr/bin/env python3
"""Finite tests over F_p[t,w], using actual length-two Witt operations.

These tests probe the multiplicative identities, divisibility and
correction cut directly. They do not prove the uniform theorem.
"""
from math import comb
from itertools import product


def mon(a=0, b=0, c=1):
    return {(a,b):c%p} if c%p else {}


def add(f, g):
    h = dict(f)
    for k, c in g.items():
        h[k] = (h.get(k,0) + c) % p
        if not h[k]:
            del h[k]
    return h


def mul(f, g):
    h = {}
    for (a,b),c in f.items():
        for (u,v),d in g.items():
            k = a+u,b+v
            h[k] = h.get(k,0) + c*d
    return {k:x%p for k,x in h.items() if x%p}


def power(x, n):
    if n == p:
        return {(p*a,p*b): c for (a,b),c in x.items()}
    y = mon()
    while n:
        if n&1:
            y = mul(x,y)
        n //= 2
        if n:
            x = mul(x,x)
    return y


def plus(x, y):
    out = add(x[1],y[1])
    for i in range(1,p):
        c = -(comb(p,i)//p)
        out = add(out,mul(mon(c=c),mul(power(x[0],i),power(y[0],p-i))))
    return add(x[0],y[0]),out


def neg(x):
    assert p % 2 == 1
    return tuple(mul(mon(c=-1),h) for h in x)


def minus(x, y):
    return plus(x,neg(y))


def times(x, y):
    return (mul(x[0],y[0]),
            add(mul(power(x[0],p),y[1]),mul(power(y[0],p),x[1])))


def wpow(x, e):
    h = const(1)
    for _ in range(e):
        h = times(h,x)
    return h


def const(c):
    return mon(c=c),mon(c=(c-c**p)//p)


def trigger(x, y):
    # A nontrivial test polynomial F^p using both slots.
    return power(add(mul(x[1],power(y[0],p)),
                     mul(power(x[0],p),neg(y)[1])),p)


def pull(i, x, y):
    return (trigger(x,y) if i==0 else
            trigger(y,x) if i==1 else trigger(minus(x,y),y))


def correction_scale(x):
    # Slot j acquires w^(p^j). Thus w-degree equals the total weight
    # in the two correction vectors after simultaneous scaling.
    return (mul(x[0],mon(b=1)),mul(x[1],mon(b=p)))


def keep(f, r):
    # Truncate in the correction direction, then specialize w=1.
    h = {}
    for (a,b), c in f.items():
        if b <= r:
            h = add(h,mon(a,c=c))
    return h


def jet(f, r):
    return {k:c for k,c in f.items() if k[0] <= r}


def check_divisors():
    count = 0
    for i, e in product(range(3),range(1,p)):
        x = (mon(a=1),mon(c=2))
        left = times(wpow(x,e),plus(const(2),correction_scale(const(3))))
        right = times(const(4),plus(const(3),correction_scale(const(-1))))
        test = pull(i,left,right)
        assert test
        # The full pullback in each direction keeps a base power
        # p*e for e>=2. A restricted correction degree keeps it too.
        if e>=2:
            assert min(a for a,b in test)>=p*e
            for r in (0,p,p*p,3*p*p):
                assert all(a>=p*e for a,b in keep(test,r))
        count+=1
    print("PASS divisors at p =",p,"for",count,"pairs (direction,e)")


def check_jets():
    # The uncorrected polynomials (3+t)^2, (4+t)^2, (5+t)^2
    # give a sum only at t=0. Correct the three simultaneously.
    t = mon(a=1),mon(a=p,c=2)
    a = [wpow(plus(const(i),t),2) for i in (3,4,5)]
    u = [const(2),const(-1),const(0)]
    ell = plus(const(2),t)
    delta = minus(plus(a[0],a[1]),a[2])
    s = plus(times(a[0],u[0]),times(a[1],u[1]))
    err = [minus(minus(s,ell),times(ui,delta)) for ui in u]
    assert all(not h.get((0,0),0) for z in err for h in z)
    corrected = [times(ai,plus(ell,d)) for ai,d in zip(a,err)]
    assert plus(corrected[0],corrected[1])==corrected[2]
    common = trigger(*corrected[:2])
    assert common and (0,0) in common
    changed = False
    for i,j in enumerate((1,0,1)):
        scaled = [times(ai,plus(ell,correction_scale(d))) for ai,d in zip(a,err)]
        output = pull(i,scaled[i],scaled[j])
        assert all(a>=b for a,b in output)
        assert keep(output,10**9)==common
        for r in (0,p,p*p,2*p*p):
            truncated = keep(output,r)
            assert jet(truncated,r)==jet(common,r)
            changed |= truncated!=common
    assert changed
    print("PASS simultaneous nonzero jets at p =",p)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for p in (5,7):
        check_divisors()
    p=7
    check_jets()
