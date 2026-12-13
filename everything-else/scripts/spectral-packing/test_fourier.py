#!/usr/bin/env python3
"""Independent diagnostics for the Fourier certificate.
The proof uses verify_fourier.py alone.
"""
from pathlib import Path
from math import pi
import numpy as np
from verify_fourier import read,roots,H,harmonics,quadrature,local,U,loglow
from fractions import Fraction as Q
import decimal
import random

def exact():
    rand=random.Random(479)
    decimal.getcontext().prec=90
    D=decimal.Decimal
    for _ in range(500):
        a,b=rand.randrange(1,10**70),rand.randrange(1,10**66)
        assert 0<=(D(a)/D(b)).ln()*D(U)-D(loglow(a,b))<10000
    for r,k in [(1,3),(3,5),(5,7)]:
        Y=np.zeros((k,r,r),dtype=object)
        for M in Y:
            for i in range(r):
                for j in range(i,r):
                    M[i,j]=M[j,i]=rand.randrange(-5000,5000)
        C,S,N,E,g=harmonics(Y)
        assert all(type(u)==int for u in C.flat)
        assert all(type(u)==int for u in S.flat)
        for c,s in [(Q(3,5),Q(4,5)),(Q(0),Q(1)),(Q(-5,13),Q(-12,13))]:
            x,y=Q(1),Q(0)
            W=np.zeros((r,r),dtype=object)
            G=C[0].copy()
            for j in range(1,len(C)):
                x,y=c*x-s*y,c*y+s*x
                G+=C[j]*x+S[j]*y
                if j<=k:
                    for i in range(r):
                        for l in range(r):W[i,l]+=Y[j-1,i,l]*(y if (i+l)%2 else 1-x)
            assert np.array_equal(W@W,G*(1-c))
        for M,D,err,weight in quadrature(C,S,N,64):
            assert all(type(u)==int for u in M.flat)
            f=local(M,D,err)/U
            ey=np.linalg.eigvalsh(np.asarray(M,dtype=float)/float(D))
            assert abs(f-e(ey))<1e-8
    print('Exact small harmonic identities and lower log bounds passed')

def e(a):return np.sum(a*np.log(np.maximum(a,1e-300)),axis=-1)

def check():
    n=6144
    cs,ss=roots(n)
    t=np.arange(n)*2*pi/n
    w=np.arange(n,dtype=float)
    w*=n-w
    T=np.abs(np.fft.fft(w))**2
    T/=T.sum()
    for vals,g in zip((cs,ss),(np.cos,np.sin)):
        assert np.max(np.abs(np.asarray(vals,dtype=float)/H-g(t)))<1e-13
    Y=read(Path(__file__).with_name('coefficients.txt')).astype(float)
    Y/=np.linalg.norm(Y)
    k,r,_=Y.shape
    even=np.arange(r)%2==np.arange(r)[:,None]%2
    E=sum((i+1)*(m*m).sum() for i,m in enumerate(Y))
    # Direct evaluation of W^2/(1−cosθ), including the removable limit at 0.
    R=np.empty((n,r,r))
    a=t[:,None]*np.arange(1,k+1)
    R[:,even]=(1-np.cos(a))@Y[:,even]
    R[:,~even]=np.sin(a)@Y[:,~even]
    R[1:]/=(np.sqrt(2)*np.sin(.5*t[1:]))[:,None,None]
    R[0]=np.sqrt(2)*sum((i+1)*m for i,m in enumerate(Y))*(~even)
    G=R@R
    del R
    A=G.mean(axis=0)
    N=np.trace(A)
    G/=N
    g=np.fft.fft(np.trace(G,axis1=1,axis2=2)).real/n
    angle=-2*np.sum(g[1:2*k]/np.arange(1,2*k))
    marg=-e(np.linalg.eigvalsh(A/N))
    energies=np.linalg.eigvalsh(G[:n//2+1])
    def avg(v):
        f=e(v)
        return (2*sum(f[1:-1])+f[0]+f[-1])/n
    p=avg(energies)
    # Independent FFT convolution against the explicit squared kernel.
    for i in range(r):
        Z=np.fft.fft(G[:,i,:],axis=0)*np.fft.fft(T)[:,None]
        G[:,i,:]=np.fft.ifft(Z,axis=0).real
    q=avg(np.linalg.eigvalsh(G[:n//2+1]))
    base=angle+marg+np.log(2*N/E)-2
    print('Unsmoothed trial %.12f'%(base+p))
    print('Positive average %.12f'%(base+q))
    print('Quadrature loss %.12f'%(p-q))
    assert base+p>base+q>.07849108
    assert abs(base+q-.078491093)<1e-9
    print('PASS  numerical normalization check')
if __name__=='__main__':
    exact()
    check()
