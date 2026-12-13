#!/usr/bin/env python3
"""Exact finite checks of the filiform decoder and schedule.

Test the truncated-exponential embedding and the normal cell over
W_s(F_p)=Z/(p^s). No integer division by a nonunit is used.
"""
from fractions import Fraction as Q
from math import factorial
from random import Random
from check_words import a, b, mul, inv, center, construct, execute


def plus(x,y):
    return tuple((u+v)%mod for u,v in zip(x,y))


def neg(x):
    return tuple((-v)%mod for v in x)


def scale(n,x):
    return tuple((n*v)%mod for v in x)


def prod(x,y):
    s=len(x)
    return tuple(sum(x[i]*y[j-i] for i in range(j+1))%mod for j in range(s))


def expx(t):
    return tuple(pow(t,i,mod)*pow(factorial(i),-1,mod)%mod for i in range(s))


def translate(t,v):
    return prod(expx(t),v)


def groupmul(g,h):
    v,z=g
    w,t=h
    return plus(v,translate(z,w)),(z+t)%mod


def groupinv(g):
    v,z=g
    return neg(translate(-z,v)),(-z)%mod


def embed(g):
    v,z=g
    out=(0,)*s
    x=(0,)+expx(1)[1:]
    for d in reversed(v):
        out=plus(prod(out,x),(d,)+(0,)*(s-1))
    return out,z%mod


def low(z,j):
    # Teichmuller digits of z modulo p^j lifted with higher slots 0.
    ans=0
    for i in range(j):
        a=(z-ans)//p**i%p
        ans=(ans+pow(a,p**(s-1),mod)*p**i)%mod
    assert (ans-z)%p**j==0
    return ans


def normal(g):
    v,t=g
    b0=low(t,1)
    w=[0]*s
    h=[0]*s
    for j in range(s):
        r=(v[j]-translate(b0,h)[j])%mod
        w[j]=low(r,j+1)
        h[j]=(r-w[j])%mod
        assert h[j]%p**(j+1)==0
    ans=tuple(w),b0
    assert groupmul(ans,(tuple(h),(t-b0)%mod))==g
    return ans


def orbit(g,x):
    return normal(groupmul(embed(g),x))


def checks(rng):
    def point():
        return tuple(rng.randrange(mod) for _ in range(s)),rng.randrange(mod)
    def hidden():
        return tuple(rng.randrange(mod)*p**(j+1)%mod for j in range(s)),rng.randrange(mod)*p%mod
    for _ in range(10):
        g=tuple(rng.randint(-400,400) for _ in range(s)),rng.randint(-100,100)
        h=tuple(rng.randint(-400,400) for _ in range(s)),rng.randint(-100,100)
        q=point()
        x=normal(q)
        y=rng.randrange(mod)
        assert embed(inv(g))==groupinv(embed(g))
        assert embed(mul(g,h))==groupmul(embed(g),embed(h))
        assert normal(groupmul(q,hidden()))==x
        assert normal(x)==x
        assert orbit(g,orbit(h,x))==orbit(mul(g,h),x)
        assert orbit(inv(g),orbit(g,x))==x
        decoded=orbit(inv(g),orbit(mul(g,center(s,y)),x))
        assert decoded==(x[0][:-1]+((x[0][-1]+y)%mod,),x[1])
        for axis in (a,b):
            t=rng.randint(-50,50)
            u=rng.randrange(p)
            v=rng.randint(-50,50)
            z=(t+low(v+u-t,1))%mod
            eta=(z-v-low(u,1))%mod
            assert eta%p==0
            c=groupmul(groupmul(embed(axis(s,eta)),x),groupinv(embed(axis(s,eta))))
            change=normal(groupmul(embed(axis(s,low(u,1))),c))
            assert orbit(mul(g,axis(s,z)),x)==orbit(mul(g,axis(s,v)),change)
        G=tuple(rng.randrange(-17**j,17**j) for j in range(1,s+1)),rng.randint(-16,16)
        word=construct(G,17)
        assert execute(s,word)==G


def schedule():
    c=384000000
    B=4*c*c
    V=4608000*B
    assert V==2717908992000000000000000
    assert B*3//2==884736000000000000
    assert 135*10**31<2*V*250000000
    assert (2*V*(1+Q(1,10**10))+3)*250000000<14*10**32
    assert Q(1,48000)-Q(1,50000)>=Q(1,2000000)
    assert Q(1,416*115)-Q(1,50000)>=Q(1,2000000)
    assert Q(4608000,50000)==Q(2304,25)
    assert Q(40000000,50000)==800
    assert Q(51,100)*Q(3,2)<1
    assert Q(51,100)*(16+Q(4,10**10))*4608000<40000000
    assert 132+Q(800,6)+Q(44,600)<267
    assert Q(1,1200000)-Q(267,c)==Q(53,c)
    assert Q(53*B,c)==81408000000
    assert Q(B,c*c)==4
    assert Q(40000000+2,25000000)<Q(3,5)*4
    assert Q(3,2*16)-Q(1,12)==Q(1,96)
    assert 40**4>=2*10**6 and 40**8<=10**13
    print("PASS exact constants in mask, tail, decoder and schedule estimates")


if __name__=="__main__":
    rng=Random(473219)
    if not __debug__: raise RuntimeError("Run with assertions enabled")
    for p in (5,11,17):
        for s in range(2,min(p,11)):
            mod=p**s
            checks(rng)
    print("PASS 210 exact Witt cells, hidden corrections and normalized central translates")
    schedule()
