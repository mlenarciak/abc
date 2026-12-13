#!/usr/bin/env python3
"""Exact tests of the two-axis masks. Python 3 standard library only."""
from math import comb, factorial
from random import Random

def C(n,k):
    return comb(n,k) if n>=0 else (-1)**k*comb(k-n-1,k)

def add(v,w):
    return tuple(x+y for x,y in zip(v,w))

def smul(a,v):
    return tuple(a*x for x in v)

def act(z,v):
    return tuple(sum(C(z,k-i)*v[i] for i in range(k+1)) for k in range(len(v)))

def mul(g,h):
    v,z=g
    w,t=h
    return add(v,act(z,w)),z+t

def inv(g):
    v,z=g
    return smul(-1,act(-z,v)),-z

def a(s,x):
    return (x,)+(0,)*(s-1),0

def b(s,z):
    return (0,)*s,z

def center(s,x):
    return (0,)*(s-1)+(x,),0

def difference(z,v):
    return add(act(z,v),smul(-1,v))

def axis_image(g,c):
    """Integer UT(s+1) image. Diagonal basis in reverse order."""
    v,z=g
    s=len(v)
    e=(1,)+(0,)*(s-1)
    def f(j):
        return tuple(sum((-1)**(j-r)*comb(j,r)*r**i for r in range(j+1)) for i in range(s))
    w=tuple(c*sum(v[j]*f(j)[i] for j in range(s)) for i in range(s))
    return tuple(tuple((z**(i-j)*comb(i,j) if j<=i else 0)
                   for j in reversed(range(s)))+(w[i],) for i in reversed(range(s)))+(b(s,0)[0]+(1,),)

def matrix_mul(g,h):
    cols=list(zip(*h))
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in cols) for row in g)

def execute(s,word):
    g=a(s,0)
    for k,n in word:
        g=mul(g,(a if k=="A" else b)(s,n))
    return g

def paint(s,j,r,R,d):
    """Word for d * (T(R)-I)^r * (T(1)-I)^(j-1-r) * e1."""
    for q in range(r+1):
        for t in range(j-r):
            n=q*R+t
            m=(-1)**(j-1-q-t)*comb(r,q)*comb(j-1-r,t)*d
            yield ("B",n)
            yield ("A",m)
            yield ("B",-n)

def construct(g,R,repair=None):
    v,z=g
    s=len(v)
    word=[]
    for j in range(1,s+1):
        if repair:
            assert all(x%repair**s==0 for x in v) and z%repair**s==0
        m=v[j-1]
        for r in ([j-1] if repair else range(j)):
            if repair:
                assert R==repair and m%repair**j==0
                d=m//repair**r
            elif r==j-1:
                d=m
            else:
                m,d=divmod(m,R)
            block=list(paint(s,j,r,R,d))
            f,t=execute(s,block)
            assert t==0 and not any(f[:j-1]) and f[j-1]==d*R**r
            assert all(abs(f[k-1])<=abs(d)*2**s*R**(r+k-j) for k in range(j,s+1))
            v=add(v,smul(-1,f))
            word+=block
        assert not any(v[:j])
    word.append(("B",z))
    assert execute(s,word)==g and len(word)<=3*s**4+1
    if repair:
        assert all(t%repair==0 for _,t in word)
    return word

def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    rng=Random(86472)
    count=0
    for s in range(2,11):
        p=11
        R=13
        c=pow(factorial(s-1),-1,p**s)
        assert c*factorial(s-1)%p**s==1
        for sign in (-1,1):
            t=sign*897
            Z=axis_image(center(s,t),c)
            assert Z[0][-1]%p**s==t%p**s
            for z in range(-5,6):
                for w in (-325,-2,0,1,13):
                    assert matrix_mul(axis_image(b(s,z),c),axis_image(b(s,w),c))==axis_image(b(s,z+w),c)
            v=a(s,t)[0]
            for i in range(s-1):
                v=difference(p,v)
            assert (v,0)==center(s,t*p**(s-1))
            g=tuple(sign*R**k for k in range(1,s+1)),sign*R
            construct(g,R)
        for rep in range(4):
            def random_point():
                return tuple(rng.randint(-R**k,R**k) for k in range(1,s+1)),rng.randint(-R,R)
            g,h=random_point(),random_point()
            assert mul(inv(g),g)==a(s,0)
            assert matrix_mul(axis_image(g,c),axis_image(h,c))==axis_image(mul(g,h),c)
            word=construct(g,R)
            g0=a(s,0)
            for letter,d in word:
                v,z=g0
                j=rng.randint(-R,R)
                assert mul(mul(g0,a(s,j)),inv(g0))==(act(z,a(s,j)[0]),0)
                assert mul(mul(g0,b(s,j)),inv(g0))==(smul(-1,difference(j,v)),j)
                g0=mul(g0,(a if letter=="A" else b)(s,d))
            assert g0==g
            x=smul(p**s,h[0]),p**s*h[1]
            y=mul(g,x)
            assert (g[1]-y[1])%p**s==0 and all((v-w)%p**s==0 for v,w in zip(g[0],y[0]))
            z=mul(inv(g),y)
            assert z==x
            construct(z,p,p)
            count+=1
    print('PASS',count,'paired words and congruence repairs, s = 2,...,10')
    print('PASS negative-binomial actions, integer UT embeddings, both-prefix conjugations, central rescaling, boundary words')
if __name__=="__main__":
    main()
