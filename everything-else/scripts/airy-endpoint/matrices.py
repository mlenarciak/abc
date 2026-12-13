#!/usr/bin/env python3
"""Optional finite matrix diagnostics."""
import math, os

def require(cond):
    if not cond: raise ArithmeticError('check failed')

for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
rng=np.random.default_rng(413781)
def close(a,b,tol=1.e-7):np.testing.assert_allclose(a,b,rtol=tol,atol=tol)
def le(a,b):require(a<=b+1.e-7*max(1,abs(b)))
def root(A):
    e,U=np.linalg.eigh(A)
    return (U*(np.maximum(e,1.e-14)**(-.5)))@U.T

def cost(A,x):
    R=A.sum(axis=0)
    J=root(R)
    w=np.trace(A,axis1=-2,axis2=-1)
    c=np.einsum('iab,jba->ij',A@J,A@J)
    close(c.sum(axis=0),w);close(c.sum(axis=1),w)
    return np.sum(c*np.abs(np.subtract.outer(x,x)))/2
def test(q,k):
    # A finite set of matrix masses whose average is diagonal.
    X=rng.normal(size=(k,q,q))
    Y=X@X.transpose(0,2,1)+0.3*np.eye(q)
    d=np.exp(rng.uniform(-7,0,q));d/=d.sum()
    T=np.sqrt(d)[:,None]*root(Y.sum(axis=0))
    M=T@Y@T.T
    sigma=np.diag(d);close(M.sum(axis=0),sigma)
    loc=rng.uniform(-5,5,k)
    m=cost(M,loc)
    # Exponential trial f(t) = 2 t e^(-t) on the positive half-line.
    # Its normalized overlap at shift h is (1+|h|)e^(-|h|).
    W=math.exp(rng.uniform(-1,2))
    eig,U=np.linalg.eigh(M)
    overlap=U.transpose(0,2,1)
    Y=np.log(eig[:,:,None])-np.log(d)[None,None,:]
    prob=eig[:,:,None]*overlap**2
    close(prob.sum(),1)
    mu=np.sum(eig*np.log(eig))-np.sum(d*np.log(d))
    close(np.sum(Y*prob),mu)
    h=np.abs(np.subtract.outer(np.log(d),np.log(d)))/W
    avg=M*((1+h)*np.exp(-h))
    close(avg.sum(axis=0),sigma)
    le(cost(avg,loc),m*(1+8/W**2))
    # Exact-enough Gauss quadrature split at each spectral threshold.
    nodes,weights=np.polynomial.legendre.leggauss(10)
    knots=np.sort(np.unique(np.append(Y.ravel(),np.arange(Y.min(),Y.max()+27*W,W))))
    left,right=knots[:-1],knots[1:]
    s=((right[:,None]+left[:,None])/2+(right[:,None]-left[:,None])*nodes/2).ravel()
    ds=((right[:,None]-left[:,None])*weights/2).ravel()
    t=np.maximum((s[:,None,None,None]-Y[None,:,:,:])/W,0)
    T=np.sqrt(eig[:,:,None])*overlap*(2*t*np.exp(-t)/math.sqrt(W))
    F=T.transpose(0,1,3,2)@T
    close(np.einsum('s,skij->kij',ds,F),avg)
    Z=np.trace(F,axis1=-2,axis2=-1).sum(axis=1)
    close(np.dot(ds,Z),1)
    close(np.dot(ds*s,Z),mu+1.5*W)
    normalized=T*np.exp(-.5*s)[:,None,None,None]*math.sqrt(W)/np.sqrt(d)[None,None,None,:]
    le(np.linalg.svd(normalized,compute_uv=False).max(),1)
    # Translation averaging for integer translations on a finite support.
    centers=[0,2,4,9,13]
    total=diag=0.
    for t in range(-max(centers),k):
        idx=[a+t for a in centers if 0<=a+t<k]
        if not idx:continue
        F=M[idx]
        R=root(F.sum(axis=0))
        c=np.einsum('iab,jba->ij',F@R,F@R)
        diag+=np.trace(c)
        total+=np.sum(c*np.abs(np.subtract.outer(idx,idx)))/2
    le(total,len(centers)*cost(M,np.arange(k)))
    le(1-total/len(centers),diag/len(centers))

for i in range(72):test(int(rng.integers(2,7)),int(rng.integers(3,10)))
print('PASS  72 finite matrix systems including spectral integration and translation averaging')
