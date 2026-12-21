"""Arithmetic checks for the count of unordered triangle exceptions.

Use the inverse of A/(k+B) to recover the parameters, check both
orientations and count the input sums. The proof of the bound is in Lean.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def tables(n):
    rad = [1]*(n+1)
    sf = list(range(n+1))
    for p in range(2,n+1):
        if rad[p]>1:
            continue
        for i in range(p,n+1,p):
            rad[i] *= p
        square = p*p
        for i in range(square,n+1,square):
            while sf[i]%square==0:
                sf[i] //= square
    return rad,sf


def triangle(a,b):
    assert 0<a<b and gcd(a,b)==1
    d = gcd(b-a,3)
    x,y,k = a*(2*b+a)//d,(b*b-a*a)//d,(a*a+a*b+b*b)//d
    assert min(x,y)>0 and gcd(x,y)==1 and x*x+x*y+y*y==k*k
    return x,y,k


def source(x,y,k):
    g = gcd(k+y,x)
    a,b = x//g,(k+y)//g
    assert triangle(a,b) == (x,y,k)
    return a,b,a+b


def rad3(t,rad):
    a,b,c = t
    return rad[a]*rad[b]*rad[c]


def sweep(X,rad):
    H = isqrt(4*X)
    triangles = set()
    sums = set()
    for c in range(3,H+1):
        for a in range(1,(c+1)//2):
            b = c-a
            if gcd(a,b)!=1:
                continue
            if rad3((a,b,c),rad) < c*c:
                sums.add((a,b,c))
            x,y,k = triangle(a,b)
            if x+y<=X:
                triangles.add((min(x,y),max(x,y),k))
    reduced = set()
    both = 0
    best,record = Fraction(),None
    for x,y,k in sorted(triangles):
        W = x+y
        r = rad3((x,y,W),rad)
        s,t = source(x,y,k),source(y,x,k)
        d = gcd(s[1]-s[0],3)
        assert t[0]*d==s[1]-s[0] and t[1]*d==s[1]+2*s[0]
        assert s[2]*t[2]==W+k and max(s[2],t[2])**2<=4*W
        assert rad3(s,rad)*rad3(t,rad)==2*r
        for source_sum in (s,t):
            C = source_sum[2]
            R = rad3(source_sum,rad)
            assert W < C*C <= 4*W
            assert C*C*C*r < R*W**3
            assert C*r < R*W**2
            for num,den in ((3,2),(5,3),(7,4),(2,1),(9,4),(5,2),(3,1)):
                if R**den < C**(2*num-3*den):
                    assert r**den < W**num
        if r < W*W:
            choices = {s,t}.intersection(sums)
            assert choices
            both += len(choices)==2
            label = min(choices)
            assert label not in reduced
            reduced.add(label)
            if Fraction(W*W,r)>best:
                best = Fraction(W*W,r)
                record = x,y,W,k,r
    assert reduced<=sums
    assert len(triangles)==31309 and len(reduced)==409
    assert record[:3]==(1701,43424,45125) and record[-1]==5414430
    print(len(triangles),"unordered triangles at W <=",X)
    print(len(reduced),"exceptions,",both,"with two eligible sources,",
          len(sums),"eligible sources of height <=",H)
    print("Maximum W squared over radical at (x,y,W,k,rad)",record,"ratio",best)


def packet_test(H,rad,sf):
    by_lattice,by_conic = defaultdict(list),defaultdict(list)
    for c in range(2,H+1):
        for a in range(1,c//2+1):
            b=c-a
            if gcd(a,b)!=1:
                continue
            z=a,b,c
            r = rad3(z,rad)
            D = tuple(sf[i] for i in z)
            E = tuple(i//rad[i] for i in z)
            rho = rad3(E,rad)
            K = D[0]*D[1]*D[2]
            assert rho*rho*K<=a*b*c and min(rho,K)<=H
            if K<=H:
                by_conic[D].append(z)
            if rho<=H and r<=c*c:
                by_lattice[E].append(z)
    def defect(z,w):
        uv = [isqrt(x*y) for x,y in zip(z,w)]
        assert all(r*r==x*y for r,x,y in zip(uv,z,w))
        return uv[2]-uv[0]-uv[1]
    matches = planes = classes = 0
    for ds,entries in by_conic.items():
        D=ds[0]*ds[1]*ds[2]
        ref=entries[0]
        groups=defaultdict(list)
        for z in entries:
            groups[gcd(D,defect(z,ref))].append(z)
        for group in groups.values():
            # The stronger chord bound, with no division or floating point.
            assert 2*D*(len(group)-1)**2 <= H
            classes+=1
            for z,w in combinations(group,2):
                distance=defect(z,w)
                assert distance>0 and distance%D==0
                assert H*abs(z[0]*w[2]-w[0]*z[2])>=D*z[2]*w[2]
                matches+=1
    for es,entries in by_lattice.items():
        rho=rad3(es,rad)
        L=es[0]*es[1]*es[2]
        for z,w in combinations(entries,2):
            diff=abs(z[0]*w[2]-w[0]*z[2])
            assert diff>0 and diff%(L*rho)==0
            assert max(z[0],w[0])<=2*L
            assert (H*z[0]+2*L*z[2])*(H*w[0]+2*L*w[2])*rho <= 16*H**2*L*diff
            planes+=1
    assert matches and planes
    print("Square-root bound on",classes,"conic classes")
    print("Coprime sums through",H,"checked",matches,"conic and",planes,"lattice separations")


if __name__=="__main__":
    X=250000
    rad,sf=tables(X)
    sweep(X,rad)
    packet_test(1800,rad,sf)
    print("PASS")
