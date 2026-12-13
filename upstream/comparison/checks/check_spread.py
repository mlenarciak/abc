#!/usr/bin/env python3
"""Finite checks for spread-optima.tex. Python 3 standard library."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


class Field:
    """Base field of order p^e, elements encoded in polynomial basis."""
    def __init__(self,p,e):
        assert p%2 and all(p%q for q in range(2,isqrt(p)+1))
        f={1:[0],2:([1,0] if p==3 else [-2,0]),3:[-1,-1,0]}[e]
        # Verify the field property by all multiplication tables below.
        q=p**e
        def enc(row):
            return sum((u%p)*p**i for i,u in enumerate(row))
        def dec(x):
            return [x//p**i%p for i in range(e)]
        def mult(x,y):
            v=[0]*(2*e-1)
            for i,a in enumerate(dec(x)):
                for j,b in enumerate(dec(y)):
                    v[i+j]+=a*b
            for i in range(2*e-2,e-1,-1):
                for j,t in enumerate(f):
                    v[i-e+j]-=t*v[i]
            return enc(v[:e])
        self.F=range(q)
        self.add=[[enc([a+b for a,b in zip(dec(x),dec(y))]) for y in self.F]
                  for x in self.F]
        self.neg=[enc([-a for a in dec(x)]) for x in self.F]
        self.mul=[[mult(x,y) for y in self.F] for x in self.F]
        assert all(sorted(row)==list(self.F) for row in self.mul[1:])
        self.squares={self.mul[x][x] for x in self.F if x}
        self.c=next(x for x in self.F if x and x not in self.squares)
        self.q,self.p=q,p


class Spread:
    """K=F[sqrt(c)] and the two families of lines."""
    def __init__(self,p,e):
        self.base=F=Field(p,e)
        self.q=q=F.q
        self.K=list(product(F.F,repeat=2))
        self.z=(0,0)
        self.one=(1,0)
        self.chi={x:self.char(x) for x in self.K}
        self.inv={x:self.inverse(x) for x in self.K if x!=self.z}
        assert all(self.mul(x,y)==self.one for x,y in self.inv.items())
        # Take a nonsquare with nonzero real part to avoid special coordinates.
        self.omega=next(x for x in self.K if self.chi[x]==-1 and x[0])
        self.sign={self.add((u,0),self.mul(self.omega,(v,0))):
                   int(u in F.squares)-int(v in F.squares) for u,v in self.K}
        self.sign[None]=1
        self.S=list(self.sign)
        assert len(self.S)==q*q+1
        self.H={x for x in self.S if self.sign[x]}
        self.pick=set(sorted(set(self.K)-self.H)[:(q*q-1)//4])
        assert len(self.H)==(q*q+1)//2
        self.m=self.mul(self.omega,(F.c,0))

    def norm(self,x):
        a,b=x
        F=self.base
        return F.add[F.mul[a][a]][F.neg[F.mul[F.c][F.mul[b][b]]]]

    def inverse(self,x):
        F=self.base
        r=F.mul[self.norm(x)].index(1)
        return F.mul[x[0]][r],F.neg[F.mul[x[1]][r]]

    def char(self,x):
        return 0 if self.norm(x)==0 else 1 if self.norm(x) in self.base.squares else -1

    def add(self,x,y):
        a=self.base.add
        return a[x[0]][y[0]],a[x[1]][y[1]]

    def sub(self,x,y):
        n=self.base.neg
        return self.add(x,(n[y[0]],n[y[1]]))

    def mul(self,x,y):
        a,b=x
        c,d=y
        F=self.base
        u,v=F.mul,F.add
        return v[u[a][c]][u[F.c][u[b][d]]],v[u[a][d]][u[b][c]]

    def check(self):
        q=self.q
        # The additive character reads the constant coefficient. Sum chi(x)
        # along each scalar orbit over F_p (including its multiplicity).
        gnum=sum(self.chi[x]*((self.base.p if x[0]%self.base.p==0 else 0)-1)
                 for x in self.K)
        gauss,rem=divmod(gnum,self.base.p-1)
        assert rem==0 and gauss**2==q*q
        bucket=[0,0]
        for t in self.S:
            u=self.z if t is None else None if t==self.z else self.mul(self.m,self.inv[t])
            assert (t in self.H)!=(u in self.H)
            a=0 if t is None else 1+sum(
                self.sign[y]*self.chi[self.sub(y,t)] for y in self.K)
            assert abs(a)==q*(t not in self.H)
            for bsign in [-1,1]:
                pair=[]
                for eps in [1,-1]:
                    c=-len(self.H)+q*q*(t in self.H)+eps*gauss*bsign*a
                    c+=2*(q*q*(t in self.pick)-len(self.pick))
                    pair.append(abs(c))
                assert sorted(pair)==[0,2*q*q*(t not in self.H)]
            bucket[int(t in self.H)]+=1
        assert bucket==[(q*q+1)//2]*2
        print(f"PASS  q={q}, N={2*q**4}, all {q*q+1} slopes and both character signs")

    def blocks(self):
        elems=list(product(self.K,repeat=2))
        def bits(x,z):
            if (x,z)==(self.z,self.z):return (1,1)
            if x==self.z:y,w=None,z
            else:y,w=self.mul(z,self.inv[x]),x
            s=self.sign[y]
            if not s:
                v=1-2*(y in self.pick)
                return v,v
            return -s*self.chi[w],s*self.chi[w]
        entries={v:bits(*v) for v in elems}
        assert all(sum(x[i] for x in entries.values())==self.q**2 for i in range(2))
        if self.q<=5:
            # Recompute the full character sums directly from the sign functions.
            p=self.base.p
            for a,b in elems:
                vals=[0,0]
                for x,y in elems:
                    r=self.add(self.mul(a,x),self.mul(b,y))
                    factor=(p if r[0]%p==0 else 0)-1
                    for i in range(2):
                        vals[i]+=entries[x,y][i]*factor
                if (a,b)==(self.z,self.z):
                    assert vals==[(p-1)*self.q**2]*2
                else:
                    t=None if b==self.z else self.sub(self.z,self.mul(a,self.inv[b]))
                    assert sorted(map(abs,vals))==[0,2*(p-1)*self.q**2*(t not in self.H)]
        def row(i,x,y):
            return [(-1)**j*entries[self.sub(x,v),self.sub(y,self.mul(self.m,u))][i^j]
                    for j in range(2) for u,v in elems]
        return [row(i,x,y) for i in range(2) for x,y in elems]

def transpose(M):
    return [list(row) for row in zip(*M)]


def bits(M):
    return [sum((int(x<0)<<j) for j,x in enumerate(row)) for row in M]


def check_nil(C,explicit):
    N=len(C)
    assert all(len(row)==N and set(row)<={-1,1} for row in C)
    row,col=bits(C),bits(transpose(C))
    # Square zero and complementary projections.
    for i in range(N):
        for j in range(N):
            assert 2*(row[i]^col[j]).bit_count()==N
            assert (row[i]^row[j]).bit_count()+(col[i]^col[j]).bit_count()==N*(i!=j)
    c=N**7//2
    assert 2*N*c==N**8 and any(C[i][i]==1 for i in range(N))
    if explicit:
        X=[[int(i==j)+c*C[i][j] for j in range(N)] for i in range(N)]
        Y=[[Q(X[i][j])+Q(C[j][i],N**8) for j in range(N)] for i in range(N)]
        def elimination(M):
            r,det=0,Q(1)
            M=[list(map(Q,v)) for v in M]
            for j in range(N):
                k=next((k for k in range(r,N) if M[k][j]),None)
                if k is None:continue
                if r!=k:
                    M[r],M[k]=M[k],M[r]
                    det=-det
                b=M[r][j]
                det*=b
                M[r]=[u/b for u in M[r]]
                for i in range(r+1,N):
                    M[i]=[x-M[i][j]*y for x,y in zip(M[i],M[r])]
                r+=1
            return r,det if r==N else 0
        if N<=18:
            assert elimination(X)==(N,1)
            assert elimination(Y)==(N//2,0)
        else:
            # Directly check X(2I-X)=I and Y^2=2Y with trace N.
            # The latter certifies rank N/2 by the idempotent Y/2.
            W = [[int(v*N**8) for v in row] for row in Y]
            assert sum(W[i][i] for i in range(N))==N**9
            for M,k,l in [(X,2,-1),(W,2*N**8,0)]:
                mt=transpose(M)
                for i,row in enumerate(M):
                    for j,column in enumerate(mt):
                        assert sum(a*b for a,b in zip(row,column))==k*row[j]+l*(i==j)
        assert max(abs(j) for row in X for j in row)==c+1
        assert all(abs(a-b)==Q(1,N**8) for x,y in zip(X,Y) for a,b in zip(x,y))
    print(f"PASS  N={N}, C^2=0, CC^t+C^tC=2NI" + (", full rational lift" if explicit else ""))


def small():
    G=list(product(range(3),repeat=2))
    def C(a,b):
        return [[1-2*int((a*(x-u)+b*(y-v))%3==0) for u,v in G] for x,y in G]
    f,g=C(1,0),C(1,1)
    A=[x+y for x,y in zip(f,g)]+[x+y for x,y in zip(g,f)]
    # Rotate the two-dimensional input by 90 degrees, flip the second sign.
    return [[(-1)**j*row[9*j+G.index((v,-u%3))] for j in range(2) for u,v in G]
            for row in A]


def main():
    check_nil([[1,1],[-1,-1]],True)
    check_nil(small(),True)
    for p,e in [(3,1),(5,1),(7,1),(3,2),(11,1),(13,1),(5,2),(3,3)]:
        S=Spread(p,e)
        S.check()
        if S.q<=5:
            check_nil(S.blocks(),S.q<=3)


if __name__=="__main__":
    main()
