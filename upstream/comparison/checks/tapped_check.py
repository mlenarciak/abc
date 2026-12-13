"""Exact integer checks for the two unequal-rank construction.

For each reduced rational b/a > 112/5, construct the state-space matrix
over Z[T]. Check its specialization at 0 is a single signed cycle, the
degrees are separated, and verify the full transfer matrix at T=2, -3
by integer cross-multiplication. No floating-point arithmetic.
"""
from collections import defaultdict
from math import gcd


def assemble(a,b):
    assert a>=2 and 5*b>112*a and gcd(a,b)==1
    c=b-a
    m=c//a-1
    length=c-m*a
    s=(a+3)//4
    assert 3*s<=a+1 and s>0 and m>=4
    eta=[(a-j)*length%a for j in range(1,a+1)]
    delta=[(i-1)*length%a for i in range(1,a+1)]
    def shift(x):
        if 0<x<s:
            return -s
        if a-s<x:
            return s
        return 0
    ein=[shift(x) for x in eta]
    eout=[shift(x) for x in delta]
    assert [0]+[-e for e in ein[:-1]]==eout
    rows=[defaultdict(int) for _ in range(b)]
    def add(i,j,p,v=1):
        assert 0<=i<b and 0<=j<b and (p==0 or s<=p<=a-s or p==a)
        rows[i][j,p]+=v
    block=0
    # Signals are lists of sparse polynomials in state coordinates.
    def unit(pos, sign=1):
        return [(pos,0,sign)]
    x=[unit(c+i) for i in range(a)]
    def minus_signal(i,sig):
        for j,p,v in sig:
            add(i,j,p,-v)

    def layer(e):
        nonlocal block,x
        y=[None]*a
        neg=[j for j,t in enumerate(e) if t==-s]
        pos=[j for j,t in enumerate(e) if t==s]
        assert len(neg)==len(pos)
        for i in range(a):
            k=block+i
            add(k,k,a)
            minus_signal(k,x[i])
            if not e[i]:
                y[i]=unit(k)
        for i,j in zip(pos,neg):
            # W=[[T^a,T^(a-s)],[0,T^a]], Q=[[1,0],[T^s,1]]
            # P=[[T^s,1],[-1,0]]. P W^-1 Q = T^-a diag(T^s,T^-s)
            u,v=block+i,block+j
            assert len(x[i])==1
            r,p,w=x[i][0]
            assert p==0
            add(u,v,a-s)
            add(v,r,s,-w)
            y[i]=unit(v)+[(u,s,1)]
            y[j]=unit(u,-1)
        x=y
        block+=a

    zero=[0]*a
    layer(ein)
    layer(zero)
    for r in range(length):
        i=block+r
        add(i,i,a)
        if r:
            add(i,i-1,0,-1)
    for j in range(a):
        u=block+(a-1-j)*length//a
        k,p,v=x[j][0]
        assert p==0 and v==1
        add(u,k,eta[j]-ein[j],-1)
    y=[]
    for i in range(a):
        k=block+length-1-i*length//a
        y.append([(k,delta[i]-eout[i],1)]+
                 ([(x[i-1][0][0],0,-1)] if i else []))
    x=y
    block+=length
    layer(zero)
    layer(eout)
    for _ in range(m-4):
        layer(zero)
    assert block==c
    for i in range(a):
        for j,p,v in x[i]:
            add(c+i,j,p,v)
    return rows

def check(a,b):
    from fractions import Fraction
    rows=assemble(a,b)
    c=b-a
    # Constant term and high block.
    perm=[]
    for i,row in enumerate(rows):
        const=[(j,t) for (j,p),t in row.items() if not p and t]
        assert len(const)==1 and abs(const[0][1])==1
        perm.append(const[0][0])
        assert [(j,t) for (j,p),t in row.items() if p==a and t]==(
                [(i,1)] if i<c else [])
    j=0
    orbit=set()
    for _ in range(b):
        assert j not in orbit
        orbit.add(j)
        j=perm[j]
    assert j==0
    m=c//a-1
    length=c-m*a
    for T in (2,-3):
        q=T**a
        z=T**length
        for j in range(a):
            # Input column T^c e_j of the low block.
            x=[0]*b
            x[c+j]=T**c
            for i,row in enumerate(rows):
                if i<c:
                    assert (i,a) in row
                    assert all(k<=i or k>=c for (k,p),t in row.items()
                               if t and p!=a) or any(
                                    k>i and p==a-(a+3)//4 for (k,p) in row)
            # Pair blocks can have backward edges, so solve by recursion.
            done=set(range(c,b))
            def solve(i):
                if i not in done:
                    total=sum(v*T**p*solve(k) for (k,p),v in rows[i].items()
                              if k!=i and v)
                    x[i]=-Fraction(total,q)
                    done.add(i)
                return x[i]
            for i in range(c):
                solve(i)
            for i in range(a):
                out=sum(v*T**p*x[k] for (k,p),v in rows[c+i].items())
                assert out==(Fraction(1,z**(j-i)) if j>=i else 0),(a,b,T,i,j,out)

if __name__=="__main__":
    pairs=[(a,b) for a in range(2,18)
           for b in range((112*a)//5+1,23*a+2) if gcd(a,b)==1]
    for a,b in pairs:
        check(a,b)
    print("PASS:",len(pairs),"reduced rank ratios, denominators 2 through 17")
    print("Verified single signed cycles at 0, degree gaps and exact transfer at 2, -3")
