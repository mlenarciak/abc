"""Exact checks for the five-coordinate interpolation, standard library only.

This script checks each correction polynomial in both sets of low coordinates.
It uses the explicit degree-p carry rather than the formal Witt API. It also
checks all three sectors of a unit-height block and the arithmetic for k>1.
"""
from math import comb

def digits(p):
    c = (p-1)//3
    d = min(p-1,(p*p-1-3*p*c)//2)
    return c,d

def price(p,n):
    c,d = digits(p)
    u,v = divmod(n%(p*p),p)
    return p*u+v if u < c else p*c+min(v,d)

def saving(p,u,v):
    c,d = digits(p)
    return 0 if u<c else p*(u-c)+max(0,v-d)

def check_interpolation(p):
    K = p*p
    c,d0 = digits(p)
    er = (0,0,0)
    one = {er:1}
    def var(i):
        return {tuple(int(j==i) for j in range(3)):1}
    def add(*terms):
        out = {}
        for P in terms:
            for a,x in P.items():
                y = (out.get(a,0)+x)%p
                if y:out[a]=y
                else:out.pop(a,None)
        return out
    def times(s,P):
        return {a:s*x%p for a,x in P.items()} if s%p else {}
    def sub(P,Q):return add(P,times(-1,Q))
    def mul(*terms):
        P=one
        for Q in sorted(terms,key=len):
            R={}
            for (a,b,c),x in P.items():
                for (u,v,w),y in Q.items():
                    key=(a+u,b+v,c+w)
                    R[key]=(R.get(key,0)+x*y)%p
            P={k:v for k,v in R.items() if v}
        return P
    def power(P,n):
        if n<0:raise ValueError(n)
        if n==0:return one
        if n==1:return P
        if n>=p:
            Q=power(P,n//p)
            return mul({(a*p,b*p,c*p):x for (a,b,c),x in Q.items()},power(P,n%p))
        Q=power(P,n//2)
        return mul(Q,Q,P if n%2 else one)
    def degree(P):
        return max((a+b+p*c for a,b,c in P),default=0)

    checked=0
    for side in ('left','right'):
        z = var(0)
        if side=='left':
            U,R=var(1),var(2)
            V=sub(U,power(z,2))
        else:
            V,X=var(1),var(2)
            U=add(V,power(z,2))
        J = add(*(times(-(comb(p,i)//p),mul(power(V,i),power(z,2*(p-i)))) for i in range(1,p)))
        if side=='left':
            W=sub(sub(R,mul(power(z,p),power(U,p))),J)
        else:
            W=add(X,mul(power(z,p),power(V,p)))
            R=add(W,mul(power(z,p),power(U,p)),J)
        for sector in (0,1):
            if sector==0:
                Q,Y,F,G = power(U,p),one,power(R,2),R
                target=power(z,4*K)
            else:
                Q,Y,F,G = power(V,p),R,power(W,3),W
                target=power(mul(U,V),K)
            L=sub(F,mul(Y,power(Q,3)))
            assert degree(L)<=(3+4*sector)*p if side=='left' else degree(L)<=5*p
            for u in range(c,p if sector==0 else (2*p)//3+1):
                r=u-c
                h=2*p-(2+sector)*u
                H=power(G,h)
                P=add(*(times(comb(u,j),mul(H,power(L,j),power(Y,u-j),power(Q,3*(u-j)-p))) for j in range(r)))
                for v in [0,*range(d0+1,p)]:
                    A=P
                    if v:
                        assert p==3*c+1 and h>0
                        T=mul(z,add(*(times(comb(d0,t)*(-1)**t,mul(power(U,d0-t),power(V,t))) for t in range(v-d0))))
                        D=times(comb(u,r),mul(power(G,h-1),T,power(L,r),power(Y,c)))
                        A=add(P,D)
                    if side=='left':
                        actual,cap=degree(A),(1+sector)*K+p*u+v
                    else:
                        actual,cap=degree(sub(target,A)),(4-sector)*K-saving(p,u,v)
                    assert actual<=cap,(p,side,sector,u,v,actual,cap)
                    checked+=1
    return checked

def check_boxes(p):
    K=p*p
    c,d=digits(p)
    C={(K,4*K),(2*K,3*K)}
    for t in [0,1]:
        for u in range(c,p if t==0 else (2*p)//3+1):
            for v in [0,*range(d+1,p)]:
                C.add(((1+t)*K+p*u+v,(4-t)*K-saving(p,u,v)))
    C |= {(m,n) for n,m in C}
    records=0
    for k in (1,2,5):
        mins={}
        for i in range(k):
            for n,m in C:
                N,M=n+(k-1+3*i)*K,m+(4*(k-1)-3*i)*K
                mins[N]=min(mins.get(N,10**20),M)
        old=10**20
        for n in range(k*K,4*k*K+1):
            old=min(old,mins.get(n,10**20))
            expected=5*K*k-n+price(p,n)
            assert old==expected,(p,k,n,old,expected)
            records+=1
    return records

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so polynomial checks remain enabled')
    boxes = products = 0
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        n=check_boxes(p)
        w=check_interpolation(p) if p<=11 else 0
        print('p',p,'capacities',n,'polynomial inequalities',w,flush=True)
        boxes += n
        products += w
    print('PASS',boxes,'capacities and',products,'polynomial inequalities')
