#!/usr/bin/env python3
"""Small, direct symbolic tests for the reciprocal change of variables."""
from itertools import product
from functools import lru_cache
from math import comb
from random import Random


@lru_cache(None)
def parts(r,w):
    if r==1:
        return ((w,),)
    return tuple(m+(j,) for j in range(w//r+1) for m in parts(r-1,w-r*j))


def addto(P, mon, x, p):
    y = (P.get(mon,0)+x)%p
    if y:
        P[mon] = y
    else:
        P.pop(mon,None)


def multiply(P,Q,p):
    R = {}
    for a,x in P.items():
        for b,y in Q.items():
            addto(R,tuple(i+j for i,j in zip(a,b)),x*y,p)
    return R


def binom(e,m):
    x = 1
    for i in range(m):
        x = x*(e-i)//(i+1)
    return x


def power_slot(r,i,e,p):
    # Coefficient of t^i in (1+x_1 t+ ... +x_r t^r)^e.
    ans = {}
    for m in parts(r,i):
        value = binom(e,sum(m))
        k = 0
        for a in m:
            k += a
            value *= comb(k,a)
        addto(ans,m,value,p)
    return ans


def transformed_data(r,w,p):
    slots = {e:[power_slot(r,i,e,p) for i in range(1,r+1)]
             for e in (-2,-1,1,2)}
    # 1/F = t/(1+y_1 t+y_2 t^2+...).
    slots[0] = [{(0,)*r:1}]+slots[-1][:-1]
    trans = {}
    for m in parts(r,w):
        data = {}
        for e,poly in slots.items():
            f = {(0,)*r:1}
            for h,a in enumerate(m):
                for _ in range(a):
                    f = multiply(f,poly[h],p)
            data[e] = f
        trans[m] = data
    return trans



def check_polynomial(r,w,p,trans,Q):
    # Compute the four power transforms directly and assemble the
    # dehomogenized reciprocal coefficients by weighted selection.
    vals = {e:{} for e in (-2,-1,1,2)}
    rec = {}
    for m,c in Q.items():
        for e,data in vals.items():
            for a,x in trans[m][e].items():
                addto(data,a,c*x,p)
        for a,x in trans[m][0].items():
            assert a[-1]==0
            key = sum(m)+2*sum(a[1:])
            addto(rec,(key,a),c*x*(-1)**a[0],p)
    deg = {e:max(map(sum,f)) for e,f in vals.items()}
    m0 = min(map(sum,Q))
    assert all(min(map(sum,f))==m0 for f in vals.values())
    h = min(key for key,a in rec)
    assert h<=3*m0
    A = {a:c for (key,a),c in rec.items() if key==h}
    assert all(a[0]+sum((i-1)*j for i,j in enumerate(a[1:],1))==w-h for a in A)
    # a[0] is the B exponent. The others correspond to Y_0,...,Y_{r-3}.
    # The last component is a zero padding slot.
    degree0 = max(a[0] for a in A)
    assert degree0<=deg[1]+deg[-1]-2*m0
    shifted = {}
    gamma = pow(16,-1,p)
    for a,c in A.items():
        for b in product(*(range(d+1) for d in a[1:])):
            x,k = c,a[0]
            for i,(u,v) in enumerate(zip(a[1:],b)):
                k += i*(u-v)
                x = x*comb(u,v)*pow(gamma,u-v,p)%p
            addto(shifted,(k,)+b,x,p)
    degree1 = max(a[0] for a in shifted)
    assert degree1<=deg[2]+deg[-2]-2*m0
    width = max(sum(a[1:]) for a in A)-min(sum(a[1:]) for a in A)
    assert 2*width<=max(map(sum,Q))-m0
    if p>r-3:
        assert w-h <= (r-3)*(degree0+degree1)
    assert (p-1)*(w-h)<=(r-3)*(p*(degree0+degree1)+width)
    return len(set(sum(a[1:]) for a in A))>1



def run():
    tests = ties = 0
    rng = Random(231104)
    for r,p in ((4,5),(5,7),(6,7),(6,13),(4,3),(6,3),(8,5),(9,3)):
        for w in range(1,11):
            trans = transformed_data(r,w,p)
            polys = [{a:1} for a in trans]
            for _ in range(10):
                polys.append({a:c for a in trans if (c:=rng.randrange(p))})
            if w==4:
                polys.append({(1,0,1)+(0,)*(r-3):1,
                              (0,2)+(0,)*(r-2):-1,
                              (4,)+(0,)*(r-1):1})
            for Q in polys:
                if Q:
                    ties += check_polynomial(r,w,p,trans,Q)
                    tests += 1
    assert ties>=4
    print("PASS reciprocal substitutions",tests,"polynomials,",ties,"ties")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    run()
