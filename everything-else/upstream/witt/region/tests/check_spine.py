"""Finite tests of the all-length scalar construction and the shift criterion.

The p-adic words test coordinate identities over F_p. They cannot certify
an infinite-field polynomial identity. The guard checks use exact integers.
"""
from functools import lru_cache
from math import comb
from random import Random


def require(condition,*args):
    if not condition:
        raise ArithmeticError(args)


def capacity(p,h,n):
    return sum((n//p**i)*p**i for i in range(h))


def greedy(p,d,N,U):
    """Greatest base-p subindex of N bounded by U, for U < p^d."""
    value=0
    for j in range(d-1,-1,-1):
        q=p**j
        if N//q%p < U//q:
            return value + N%(q*p)
        value += U//q*q
        U %= q
    return value


def first(lo,hi,condition):
    while lo < hi:
        t=(lo+hi)//2
        if condition(t):hi=t
        else:lo=t+1
    return lo


def certificate(p,h):
    K=p**(h-1)
    F=lambda t:capacity(p,h,p*t)//p
    U=first(1,K,lambda t:F(t)>=K)-1
    require(F(U)<K<=F(U+1),'threshold',p,h)
    checks=[]
    for d in range(h-1):
        q=p**d
        a=U//q*q
        if a%(p*q)==0:
            checks.append(0)
            continue
        x=first(1,q,lambda t:F(a+t)>=K+t)
        require(F(a+x-1)<K+x-1,'left',p,h,d)
        z=greedy(p,d,x,U%q)
        if q+z>2*x:
            require(x<q and F(a+x)>=K+x and F(a+z)<K,'hole',p,h,d)
            checks.append(-x)
        else:
            checks.append(x)
    return U,checks


def brute(p,h):
    """Enumerate the guard directly, using ordinary binomial coefficients."""
    K=p**(h-1)
    F=[capacity(p,h,p*j)//p for j in range(K+1)]
    U,checks=certificate(p,h)
    require(U==max(i for i,f in enumerate(F) if f<K),'U',p,h)
    maxima=0
    for x in range(K):
        want=max(i for i in range(min(U,x)+1) if comb(x,i)%p)
        require(greedy(p,h-1,x,U)==want,'greedy',p,h,x,want)
        maxima+=1
    for d,saved in enumerate(checks):
        q=p**d
        ok=True
        for a in range(q,K,q):
            if a%(p*q)==0 or F[a]>=K:continue
            for x in range(q):
                if F[a+x]<K+x:continue
                for z in range(x+1):
                    if 2*x<q+z and F[a+z]<K and comb(x,z)%p:
                        ok=False
                        break
                if not ok:break
            if not ok:break
        require(ok==(saved>=0),'guard',p,h,d,saved)
    return maxima


def scalar_words(p,h):
    modulus=p**(h+1)
    lift=[pow(a,p**h,modulus) for a in range(p)]
    def digit(t,j):
        for _ in range(j):
            t=(t-lift[t%p])//p
        return t%p
    rand=Random(270733*p+h)
    calls=products=0
    for X in [0,1,modulus-1]+[rand.randrange(modulus) for _ in range(13)]:
        Z=X*pow(1-p*X,-1,modulus)%modulus
        x=X%p
        @lru_cache(None)
        def pair(i,j,e):
            require(e>=0,'recursion',p,h,i,j,e)
            if i==0:return 0,-pow(X,j,modulus)*p**e%modulus
            if j==0:return pow(Z,i,modulus)*p**e%modulus,0
            P,Q=pair(i,j-1,e-1)
            R,S=pair(i-1,j,e-1)
            return (P-R)%modulus,(Q-S)%modulus
        def atom(e,t,i):
            K=t*p**e
            if i==0:return 0,-pow(x,K,p)%p
            if i==t:return pow(x,K,p),0
            L,R=pair(i,t-i,e)
            A,B=digit(L,e),digit(R,e)
            require((A-B-pow(x,K,p))%p==0,'atom',p,h,e,t,i)
            return A,B
        @lru_cache(None)
        def price(d,t,n):
            v=0
            room=t*p**d-1
            for j in range(d-1,-1,-1):
                q=p**j
                step=min(n//q%p,room//((j+1)*q))
                room-=step*(j+1)*q
                v+=step*q
            return v
        @lru_cache(None)
        def solve(d,t,n,m):
            nonlocal calls,products
            calls+=1
            P=p**d
            K=t*P
            require(1<=t<=d+1,'power',d,t)
            if n>=K:return pow(x,K,p),0
            if m>=K:return 0,-pow(x,K,p)%p
            require(n>=0 and m>=0 and K+price(d,t,n)<=n+m,'budget',p,h,d,t,n,m)
            if capacity(p,d+1,n%P)<K:
                i=n//P
                require(m>=(t-i)*P,'coarse',p,h,d,t,n,m)
                return atom(d,t,i)
            products+=1
            q=P//p
            c=(t*p-1)//d
            L=t*p-c*d
            require(c<=n//q%p and 1<=L<=d,'digits',p,h,d,t,n,c)
            powers={0:(1,1)}
            atoms=[atom(d-1,d,i) for i in range(d+1)]
            for _ in range(c):
                new={}
                for j,(A,B) in powers.items():
                    for i in range(d):
                        left=atoms[i+1][0]-atoms[i][0]
                        right=atoms[i+1][1]-atoms[i][1]
                        require((left-right)%p==0,'paired')
                        idx=j+i+1
                        a,b=new.get(idx,(0,0))
                        new[idx]=(a+A*left)%p,(b+B*right)%p
                powers=new
            A=B=0
            for j,(a,b) in powers.items():
                u=n-j*q
                v=m-((d+1)*c-j)*q
                l,r=solve(d-1,L,u,v)
                require((u>=0 or l==0) and (v>=0 or r==0),'charge')
                A+=a*l
                B+=b*r
            require((A-B-pow(x,K,p))%p==0,'product',p,h,d,t,n,m)
            return A%p,B%p
        for t in (1,rand.randint(1,h+1)):
            for n in (t*p**h-1,rand.randrange(t*p**h),rand.randrange(t*p**h)):
                m=t*p**h+price(h,t,n)-n
                left,right=solve(h,t,n,m)
                require((left-right-pow(x,t*p**h,p))%p==0,'scalar',p,h,t,n,m)
    return calls,products


if __name__=='__main__':
    total=good=maxima=calls=products=0
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        for h in range(1,33):
            U,checks=certificate(p,h)
            ok=all(x>=0 for x in checks)
            total+=1
            good+=ok
            if h==4:require(ok==(p in (2,5) or p%4==3),'h4',p)
            if h>=2 and (p+1)%h==0:
                require(ok and U+1==(p+1)//h*p**(h-2),'balanced',p,h)
            if h>=4 and p>h and 1<=p%h and 2*(p%h)+3<=h:
                require(not ok,'small residue',p,h)
            if h<=10 and p**(h-1)<=512:maxima+=brute(p,h)
            if p<=19 and h<=10:
                u,v=scalar_words(p,h)
                calls+=u
                products+=v
            if (p,h) in [(2,8),(2,9),(5,4),(7,5),(13,4)]:
                print('p',p,'h',h,'U',U,'checks',checks)
    print('PASS',total,'guards,',good,'pass,',total-good,'fail')
    print('PASS',maxima,'direct greedy maxima and associated window checks')
    print('PASS',calls,'scalar calls including',products,'recursive products')
