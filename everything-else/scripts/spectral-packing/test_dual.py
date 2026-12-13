#!/usr/bin/env python3
"""Numerical checks of spectral limits, shift identities and normalization.
NumPy only. These checks are independent of the rational packing certificate.
"""
import numpy as np
from math import pi

def ent(ev):
    z=np.maximum(ev,0.)
    return (z*np.log(np.maximum(z,1e-300))).sum(axis=-1)

def field(p):
    # A positive 2-by-2 field with smooth compact support.
    b=1./np.maximum(1.-(p/4)**2,1e-300)
    z=np.exp(-b)
    A=np.empty((len(p),2,2))
    A[:,0,0]=1+.1*p
    A[:,1,0]=A[:,0,1]=.23*np.sin(1.7*p)
    A[:,1,1]=.55+.25*np.cos(1.4*p)
    return A*z[:,None,None]

def fourier():
    n=4096
    step=128./n
    x=np.arange(n)*step-64.
    W=field(x)
    norm=np.sqrt(step*np.sum(W**2))
    W/=norm
    A=step*np.sum(W@W,axis=0)
    k=2*pi*np.fft.fftfreq(n,d=step)
    def energy(B):
        return step/n*(np.abs(k)@(np.abs(np.fft.fft(B,axis=0))**2).sum((1,2)))
    S=step*ent(np.linalg.eigvalsh(W)**2).sum()-ent(np.linalg.eigvalsh(A))
    E=energy(W)
    print("Fourier S+log(2pi), E",S+np.log(2*pi),E)
    p,V=np.linalg.eigh(A)
    W=V.T@W@V
    eps=.07
    a=1.5*pi
    for i in [0,1]:
        P=np.tile(np.eye(3,2,dtype=complex),(n,1,1))
        P[:,i,i]=np.sqrt(1-eps)
        P[:,2,i]=np.sqrt(eps)*np.exp(-1j*x*a)
        H=P@W@P.conj().transpose(0,2,1)
        aprime=step*np.sum(H@H,axis=0)
        B=np.sum(np.exp(1j*x*a)[:,None,None]*(W@W),axis=0)*step
        tt=p[i]-(np.abs(B[:,i])**2/p).sum()
        assert 0<tt<p[i]
        h=-ent(np.asarray([p[i],1.-p[i]]))
        gain=-ent(np.linalg.eigvalsh(aprime))+ent(p)
        cost=energy(H)-E
        assert gain>=eps*(tt*(np.log(1./eps)-1.)-h)
        assert cost<=2.*eps*p[i]*a+1e-8
        print("shift",i,"entropy change",gain,"energy change",cost)
    return norm,S+np.log(2*pi),E

def compression(l,norm):
    # Half-period compression on [0,l] with step 1/10.
    n=l*10
    p=np.arange(-2*l,2*l)*pi/l
    W=field(p)/norm
    x=np.arange(n)*.1
    Ts=np.einsum("ab,bij->aij",np.exp(1j*x[:,None]*p[None,:]),W)/(2*l)
    I=np.arange(n)
    idx=I[:,None]-I[None,:]
    T=Ts[np.abs(idx)]
    T[idx<0]=T[idx<0].conj()
    T*=.1
    B=np.einsum("abij,abkj->aik",T,T.conj())
    C=(np.abs(T)**2).sum((2,3))
    Z=C.sum()
    E=.1*np.sum(C*np.abs(idx))/Z
    evals=np.linalg.eigvalsh(T.transpose(0,2,1,3).reshape(n*2,n*2))
    h=(ent(evals**2)-ent(np.linalg.eigvalsh(B)).sum())/Z+np.log(.1)
    print("length",l,"interval entropy",h,"twice mean cut",E)
    return h,E

if __name__=="__main__":
    norm,S,E=fourier()
    for l in [8,16,32,64]:
        h,e=compression(l,norm)
    assert abs(h-S)<.01 and abs(e-E)<.01
