#!/usr/bin/env python3
"""Integer check of a matrix Fourier certificate.
NumPy provides object arrays for exact arithmetic. Floating eigendecompositions
only propose integer witnesses, all of which are verified with integer operations.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt, factorial
import numpy as np

if not __debug__: raise RuntimeError("Run with assertions enabled")
U=10**22

def log_two():
    z=Q(1,3)
    v=2*sum(z**(2*i+1)/(2*i+1) for i in range(25))
    return (U*v)//1, (U*(v+2*z**51/(51*(1-z*z))))//1+1

LO,HI=log_two()

def loglow(a,b):
    # Return an integer at most U log(a/b).
    assert min(a,b)>0 and type(a)==type(b)==int
    k=a.bit_length()-b.bit_length()
    if k>=0:b <<= k
    else:a <<= -k
    if a<b:
        k-=1
        a*=2
    assert b<=a<2*b
    z=U*(a-b)//(a+b)
    y=z
    v=k*(HI if k<0 else LO)
    for i in range(25):
        v+=2*(y//(2*i+1))
        y=y*z*z//(U*U)
    return v

def read(path):
    r,k,*data=map(int,path.read_text(encoding="ascii").split())
    assert k>0 and r>0 and len(data)==k*r*(r+1)//2
    Y=np.zeros((k,r,r),dtype=object)
    j=0
    for M in Y:
        for i in range(r):
            for l in range(i,r):
                M[i,l]=M[l,i]=data[j]
                j+=1
    return Y

def harmonics(Y):
    # Y_j stores C_j on equal parities and D_j on opposite parities.
    k,r,_=Y.shape
    even=np.arange(r)%2==np.arange(r)[:,None]%2
    T=Y[::-1].cumsum(axis=0)[::-1]
    a,b=T*even,T*(~even)
    C=np.zeros((2*k,r,r),dtype=object)
    S=np.zeros_like(C)
    for i in range(k):
        for j in range(k):
            aa,ab,ba,bb=a[i]@a[j],a[i]@b[j],b[i]@a[j],b[i]@b[j]
            C[i+j+1]+=bb-aa
            S[i+j+1]+=ab+ba
            C[abs(i-j)]+=aa+bb
            if i>j:S[i-j]+=ab-ba
            if i<j:S[j-i]+=ba-ab
    assert not C[:,~even].any() and not S[:,even].any()
    assert np.array_equal(C,C.transpose(0,2,1)) and np.array_equal(S,S.transpose(0,2,1))
    A=C[0]
    N=A.trace()
    E=sum((i+1)*(m*m).sum() for i,m in enumerate(Y))
    assert min(N,E)>0
    angular=sum((-U*m.trace())//(i*N) for i,m in enumerate(C) if i)
    return C,S,N,E,angular

def marginal(A,N):
    # Weyl eigenvalue bound for the marginal relative to its diagonal.
    d=A.diagonal()
    err=max(abs(A).sum(1)-d)
    assert min(d)>err
    return sum((p-err)*loglow(N,min(N,p+err)) for p in d)//N

H=1<<68

def roots(n):
    # cos and sin at j*2*pi/n, each scaled by H with error at most two.
    T=1<<192
    assert n>=8 and 6*n*H<isqrt(T)
    m,c=(6,T//2) if n%3==0 else (4,0)
    while m<n:
        c=isqrt(T*(T+c)//2)
        m*=2
    assert m==n
    s=isqrt(T*T-c*c)
    a,b=T,0
    cs,ss=[],[]
    for _ in range(n):
        cs.append(a*H//T)
        ss.append(b*H//T)
        a,b=(c*a-s*b)//T,(s*a+c*b)//T
    return np.array(cs,dtype=object),np.array(ss,dtype=object)

def quadrature(C,S,N,n):
    # A positive degree < n kernel with rational Fourier coefficients.
    k,r,_=C.shape
    assert k<n
    w=[j*(n-j) for j in range(n)]
    B=[sum(a*b for a,b in zip(w,w[j:])) for j in range(k)]
    c,s=roots(n)
    # The normalized trial matrices differ entrywise from R_j/D by <=err/D.
    D=B[0]*H*N
    err=2*sum(b*max(abs(m).flat) for b,m in zip(B[1:],(C+S)[1:]))
    F=np.array(B,dtype=object)[:,None,None]*(C+S)
    even=np.arange(r)%2==np.arange(r)[:,None]%2
    # Symmetry lets us evaluate only the first half of the angles.
    for a in range(0,n//2+1,32):
        z=np.arange(a,min(n//2+1,a+32))
        idx=(z[:,None]*np.arange(k)[None,:])%n
        G=np.empty((len(z),r,r),dtype=object)
        G[:,even]=c[idx]@F[:,even]
        G[:,~even]=s[idx]@F[:,~even]
        for j,M in zip(z,G):
            yield M,D,err,1 if j==0 or j==n//2 else 2

def hint(M):
    # An untrusted heuristic. Any integer r-by-r matrix passing the
    # orthogonality test in local() gives a valid lower bound.
    v=1<<48
    _,R=np.linalg.eigh(np.asarray(M,dtype=float))
    V=np.array([[round(v*x) for x in row.tolist()] for row in R],dtype=object)
    assert V.shape==M.shape and all(type(z)==int for z in V.flat)
    return V,v

def local(M,D,err):
    V,v=hint(M)
    r=len(M)
    T=V.T@V
    for j in range(r):T[j,j]-=v*v
    L=max(abs(T).sum(1))
    assert 0<=L<v*v
    D1=v*v+L
    Z=D*D1
    B=r*err*D1
    # Each a/Z approximates a diagonal element in the normalized frame.
    A=(V*(M@V)).sum(0)
    total=-2*r*L*D*U
    for a in A:
        lo,hi=max(0,a-B),max(1,a+B)
        assert lo<=hi
        slope=U+loglow(hi,Z)
        total+=slope*(hi if slope<0 else lo)-U*hi
    return total//Z

def verify(path,n):
    Y=read(path)
    print('dimension',len(Y[0]),'degree',len(Y),'nodes',n,flush=True)
    C,S,N,E,g=harmonics(Y)
    h=marginal(C[0],N)
    const=loglow(2*N,E)-2*U
    print('angle, marginal, constant',g,h,const,flush=True)
    v=0
    for j,(M,D,err,weight) in enumerate(quadrature(C,S,N,n)):
        v+=weight*local(M,D,err)
        if j%512==0:print('node',j,'checked',flush=True)
    assert j==n//2
    gamma=g+h+const+v//n
    print('local',v//n,'gain',gamma,'scale',U,flush=True)
    return Q(gamma,U)

if __name__=='__main__':
    gamma=verify(Path(__file__).with_name('coefficients.txt'),6144)
    assert gamma>Q('0.07849108')
    ex=sum(Q('1.07849108')**i/factorial(i) for i in range(28))
    assert ex>2/Q('0.6802167') and ex>(Q('6.85885')/4)**2
    assert ex>Q('2.9402396')
    print('PASS  D < 0.6802167 and arithmetic constant 6.85885')
