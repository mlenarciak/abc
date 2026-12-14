#!/usr/bin/env python3
"""Independent degree minima and Witt identities, standard library only.

Recover the full positive chart from the ghost equation
(1 - V(X))(1 + V(Z)) = 1 on universal coordinates before reduction.
The rank calculation makes no use of the interpolation formulas.
"""
from functools import lru_cache


def add(A, B, q, scale=1):
    out = A.copy()
    for e, v in B.items():
        w = (out.get(e, 0) + v * scale) % q
        if w:
            out[e] = w
        else:
            out.pop(e, None)
    return out


def multiply(A, B, q):
    out = {}
    for (x,y,z,t), v in A.items():
        for (i,j,k,l), w in B.items():
            e = (x+i,y+j,z+k,t+l)
            out[e] = (out.get(e, 0) + v*w) % q
    return {e: v for e, v in out.items() if v}


def power(A, n, q):
    P = {(0,)*4: 1}
    while n:
        if n & 1:
            P = multiply(P, A, q)
        n //= 2
        if n:
            A = multiply(A, A, q)
    return P


def chart(p):
    # Recursively invert the ghosts mod p^(j+1) and divide by p^j.
    # Lifting an earlier coordinate modulo p is enough, since its error
    # after raising to p^(j-k) and multiplying by p^k vanishes mod p^(j+1).
    one = {(0,)*4: 1}
    V = []
    for j in range(1, 5):
        q = p**(j+1)
        H = {tuple(p**(j-k) if i == k else 0 for i in range(1,5)): p**k
             for k in range(1, j+1)}
        J = one
        for _ in range(j):
            J = add(one, multiply(H, J, q), q)
        if multiply(add(one, H, q, -1), J, q) != one:
            raise ArithmeticError("ghost inverse")
        J = add(J, one, q, -1)
        for k, A in enumerate(V, start=1):
            J = add(J, power(A, p**(j-k), q), q, -p**k)
        if not all(v % p**j == 0 for v in J.values()):
            raise ArithmeticError("ghost division")
        V.append({e: v // p**j for e, v in J.items()})
    V[0] = power(V[0],p,p)
    if any(a%p for H in V for a,*_ in H):
        raise ArithmeticError("zeroth-coordinate residue")
    return [{(a//p,b,c,d):x for (a,b,c,d),x in H.items()} for H in V]


def price(p,n):
    # Universal lower bound via nonzero binomial coefficients.
    u,v = divmod(n%(p*p),p)
    return max(p*a+b for a in range(u+1) for b in range(v+1)
               if 3*p*a+2*b < p*p)


def subtract(p, vector, scalar, other):
    for t, v in other.items():
        a = (vector.get(t, 0) - scalar*v) % p
        if a:
            vector[t] = a
        else:
            vector.pop(t, None)


def test(p, cap):
    substitution = chart(p)
    K = p*p
    basis = {}
    any_term, pure_term = {}, {}
    boxes = 0

    @lru_cache(maxsize=2048)
    def image(a,b,c,d):
        if a:
            return multiply(substitution[0],image(a-1,b,c,d),p)
        if b:
            return multiply(substitution[1],image(0,b-1,c,d),p)
        if c:
            return multiply(substitution[2],image(0,0,c-1,d),p)
        if d:
            return multiply(substitution[3],image(0,0,0,d-1),p)
        return {(0,0,0,0):1}

    @lru_cache(maxsize=None)
    def order(t):
        return t[0]+t[1]+p*t[2]+K*t[3], t

    for n in range(cap+1):
        for d in range(n//K+1):
            for c in range((n-K*d)//p+1):
                for b in range(n-K*d-p*c+1):
                    e = (n-K*d-p*c-b,b,c,d)
                    column = image(*e).copy()
                    source = {e:1} if d else {}
                    while column:
                        lead = max(column,key=order)
                        if lead not in basis:
                            break
                        previous, prev_source = basis[lead]
                        scalar = (column[lead]*pow(previous[lead],-1,p)) % p
                        subtract(p,column,scalar,previous)
                        subtract(p,source,scalar,prev_source)
                    if not column:
                        raise ArithmeticError(('singular substitution',p,e))
                    basis[lead] = column,source
                    m = order(lead)[0]
                    for a,j,i,k in source:
                        any_term[k] = min(any_term.get(k,m),m)
                        if a == j == i == 0:
                            pure_term[k] = min(pure_term.get(k,m),m)
        # Each opposite degree cut is spanned by the reduced columns
        # whose distinct leading monomials have weight below that cut.
        for k in range(1,n//K+1):
            bound = max(K*k,5*K*k+price(p,n)-n)
            actual = any_term[k],pure_term[k]
            if actual != (bound,bound):
                raise ArithmeticError((p,n,k,actual,bound))
            boxes += 1
    print('p',p,'cap',cap,'columns',len(basis),'minima',boxes,flush=True)
    return boxes


def teich(p):
    # W_4(F_p) is Z/p^4. Check the two central identities directly.
    M = p**4
    L = [pow(a,p**3,M) for a in range(p)]
    def digit(t):
        return ((t-L[t%p])//p)%p
    def tail(t):
        return (t-L[t%p])//p
    for X in range(M):
        Z = X*pow(1-p*X,-1,M)%M
        z,U,V = X%p,digit(Z),digit(X)
        R,B = digit(tail(Z)),digit(tail(X))
        J = (L[V]+L[z*z%p]-L[U])//p
        if (U-V-z*z)%p or (R-z*U-J-B-z*V)%p:
            raise ArithmeticError(('first two',p,X))
        P = digit(tail(tail(Z))-L[z*U%p])-z*R
        Q = digit(tail(tail(X))+L[z*V%p]+J)+z*B
        if (P-Q-U*V)%p:
            raise ArithmeticError(('center',p,X))
    return M


if __name__ == '__main__':
    count = sum(teich(p) for p in (2,3,5,7,11,13,17,19))
    print('PASS',count,'individual Witt vectors',flush=True)
    total = sum(test(p,cap) for p,cap in ((2,20),(3,27),(5,37)))
    print('PASS',total,'degree minima, each tested with both arbitrary and pure top support')
