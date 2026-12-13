"""Standard-library controls for the lifting estimates in Note 95."""
from math import log, isqrt

def primes(y):
    sieve = bytearray([1])*(y+1)
    for p in range(2,y+1):
        if not sieve[p]:
            continue
        yield p
        for n in range(p*p,y+1,p):
            sieve[n] = 0


def e_q(q,a):
    e=1
    while pow(a,q-1,q**(e+1))==1:
        e+=1
    return e


def active(q):
    z = 169
    for b in range((q-1)//2):
        if z%q==q-1:
            return b
        z = z*841%q
        if z==169%q:
            break


def incidence(q,b):
    k = 0
    while (1+169*pow(841,b,q**(k+1)))%q**(k+1)==0:
        k+=1
    return k


def check(limit):
    commons=0
    incidences=0
    lifts=0
    first=[]
    for q in primes(limit):
        if q in (2,13,29):
            continue
        H,G=e_q(q,13),e_q(q,29)
        e=min(H,G)
        assert e*log(q)<log(377)*isqrt(q-1)
        commons+=e*log(q)
        if q%4==3:
            continue
        b=active(q)
        if b is None:
            continue
        incidences+=1
        z=1
        for d in range(1,q):
            z=z*841%q
            if z==1:
                break
        assert d>b and pow(841,d,q**e)==1 and (q-1)%d==0
        assert e*log(q)<=2*log(377)*isqrt(d)+log(2)
        assert incidence(q,b)>=e
        if G>e:
            assert all(incidence(q,b+t*d)==e for t in (0,1,7,17,121))
            continue
        for j in range(1,5):
            n=d*q**(j-1)
            M=q**(e+j)
            assert (pow(841,n,M)-1)%M
            A=(1+169*pow(841,b,M))%M
            C=169*pow(841,b,M)*(pow(841,n,M)-1)%M
            assert A%(M//q)==0 and C%(M//q)==0
            c=-(A//(M//q))*pow(C//(M//q),-1,q)%q
            b+=c*n
            assert incidence(q,b)>=e+j
            assert incidence(q,b+n)==e+j-1
            if b:
                v=0
                while b%q**(v+1)==0:
                    v+=1
                assert H==G+v
            if j==1:
                lifts+=1
                if b and G==H==1 and len(first)<10:
                    first.append((q,b,d,incidence(q,b)))
    print('q up to',limit,'common log mass',round(commons,3),'active primes',incidences,
          'four successive excess lifts checked at',lifts,'primes')
    print('first examples q,b,d,v_q(F_b) with h_13=h_29=1',first)


if __name__=='__main__':
    check(20000)
