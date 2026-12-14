"""Finite tests of the exact equality grid, using p-adic integer arithmetic.

For k=F_p the ordinary Witt coordinates are the Teichmuller digits of
an integer modulo p^(h+1). The global polynomial theorem requires an
infinite field. These tests are checks of identities and boundary cases.
"""
from functools import lru_cache
from random import Random


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def run(p,h):
    modulus = p**(h+1)
    K = p**h
    lift = [pow(a,K,modulus) for a in range(p)]
    def decompose(x):
        digits, heads = [],[0]
        u = x%modulus
        for i in range(h+1):
            t = u%p
            digits.append(t)
            heads.append(heads[-1]+lift[t]*p**i)
            u = (u-lift[t])//p
        return digits,heads
    d = next(e for e in range(1,h+1) if p**(h-e)<=e+1)
    m = p**(h-d)
    require(d < p*m and d<=h,(p,h,'index'))
    for e in range(1,h+1):
        q = p**e
        F = lambda t: sum((t//p**j)*p**j for j in range(h))
        require((e<=p**(h-e)) == (F(q-1)<K),(p,h,e,'necessity'))
        require((p**(h-e)<=e+1) == (F(q)>=K),(p,h,e,'sufficiency'))
        require((e<p**(h-e+1)) == (F(q//p)<K),(p,h,e,'equality'))
    seed = Random(99991*p+h)
    vectors = list(range(modulus)) if modulus<=256 else [0,1,modulus-1,p**h]+[
        seed.randrange(modulus) for _ in range(60)]
    count = 0
    for X in vectors:
        Z = X*pow(1-p*X,-1,modulus)%modulus
        xDigit,xHead = decompose(X)
        zDigit,_ = decompose(Z)
        require(zDigit[0]==xDigit[0],(p,h,X,'zero'))
        @lru_cache(maxsize=None)
        def pair(i,j,e):
            if i==0:return 0,-pow(X,j,modulus)*p**e%modulus
            if j==0:return pow(Z,i,modulus)*p**e%modulus,0
            P,Q = pair(i,j-1,e-1)
            R,S = pair(i-1,j,e-1)
            return (P-R)%modulus,(Q-S)%modulus
        lower = []
        for i in range(m+1):
            L,R = pair(i,m-i,d)
            A,B = decompose(L)[0][d],decompose(R)[0][d]
            require((L-R-p**d*pow(Z,i,modulus)*pow(X,m-i,modulus))%modulus==0,
                    (p,h,X,i,'mixed powers'))
            require((A-B-pow(zDigit[0],K,p))%p==0,(p,h,X,i,'scalar'))
            lower.append((A,B))
        def partial(a):
            return sum(p**j*pow(X,j+1,modulus) for j in range(a))%modulus
        for b in range(h):
            a = h-1-b
            init = decompose(sum((-p)**j*pow(Z,j+1,modulus) for j in range(b)))[1][b]
            require(init==xHead[b],(p,h,X,b,'opposite truncation'))
            S = decompose(Z-p*Z*init)[0]
            R = decompose(X+p*partial(a)*(X-xHead[b]))[0]
            C = decompose(X+p*partial(a-1)*(X-xHead[b]))[0][h-1] if a else 0
            W = S[h-1]
            require(W==R[h-1],(p,h,X,b,'common'))
            require((S[h]-R[h]-pow(W-C,p,p)*pow(zDigit[0],K,p))%p==0,
                    (p,h,X,b,'adjacent'))
            for i,(A,B) in enumerate(lower):
                left = S[h]-pow(W,p,p)*A
                right = R[h]-pow(R[h-1],p,p)*B-pow(C,p,p)*pow(zDigit[0],K,p)
                require((left-right)%p==0,(p,h,X,b,i,'interpolation'))
                count += 1
    return len(vectors),count

if __name__=='__main__':
    words = tests = 0
    for p in (2,3,5,7,11,13,17,19):
        for h in range(1,17):
            w,t=run(p,h)
            words+=w
            tests+=t
        print('p',p,'h 1..16 passed')
    print('PASS',words,'Witt vectors',tests,'interpolated coordinates')
