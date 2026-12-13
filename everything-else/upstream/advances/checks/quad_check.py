"""Independent finite checks for Square divisors and asymmetric Witt orders.

Run with Python 3.11 or later. Signed weights, jet identities, and prime
groupings use exact integers. The finite geometric model uses rational
Boltzmann factors and exact Fraction sums. The last table is numerical and
uses 80-digit Decimal arithmetic. No external packages or data files.
"""

from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import product
from math import ceil, log
from random import Random


def signed_slots():
    count = 0
    for k, e, p, j in product((32, 37, 46, 100, 10000), range(1, 200),
                              (2, 3, 37, 101), range(26)):
        w = p**j
        r = 0 if not j else max(2, j*k-2*(k-2))
        q = 0 if not j else j*k-(k-2)
        # Exact signed output identity, multiplied by k*e.
        assert e*q*w+(k-2)*((e-2)*w-e*int(j == 0)) == k*e*j*w-2*(k-2)*w
        assert j*k-2*(k-2) <= r <= q <= j*k
        assert q-r == (k-2)*int(j>=2)
        assert j == 0 or r >= 2
        if j>=2:
            for i in range(1, j):
                # Any pair of positive slots of sum j saturates the input rate.
                assert i*k-(k-2)+(j-i)*k-(k-2) == r
        count += 1
    return count


def order_checks():
    count = 0
    # Test the entire restoration interval by checking both affine endpoints.
    for m in (10**16, 10**20+33, 2**100, 10**100, 2**2000):
        k = ceil(log(m))
        for e,h in product(range(2, 2500), range(5)):
            T = m**3+h
            for num, den in ((4,m), (1,56)):
                # Restored t'=num/den. Common multiplier 84*m*den.
                old = (91*(e-1)*num+6*(e-2)*den)*m*T
                new = (84*(e-1)*num+(e-2)*(6*den-42*num))*m*(T+2)
                assert old-new >= 84*m*den*5*e*m
                post = new-84*den*e*(T+2)
                # The exact real unrounded quota 2(T+2)/7.
                term = 12*den*m*(e-1)-(6*den*m-42*m*num+84*den)*e
                assert post == (T+2)*term
                # Charge after floors and removal of derivative copies.
                quota = max(0, ((2*T+4)//7)*term//(24*den*m))
                remaining = max(0,quota-3*((T+2)//(m*m)))
                rhs = (T+2)*(16*num*m*(e-1)+den*m*(e-2)-48*den*e)
                assert remaining*16*den*m >= rhs
            # First energy for the aligned directions, using D/18-E.
            assert (k-2)*(10*m+90*e) >= k*(9*m+45*(e-1))
            if e>=3:
                # Weak shift n/54 with A/D=1/8, t=1/60.
                n=e-2
                assert 54*(k-2)*(105*n-14*(n+1)-60*n) >= k*840*n
            count += 1
    return count


def stride_checks():
    count = 0
    for degree in range(10,55,2):
        for power in range(2,30):
            # For fixed positive tails x,y, eligibility is independent
            # of y except for the upper degree bound. Test y=0.
            threshold=(degree//2-2)*power-degree
            minimum=(degree//2-1)*power
            for x in range(power*degree+1):
                lo=max(0, minimum-x)
                hi=min(power*degree-x, threshold-1)
                start=lo+(-x-lo)%power
                candidates=range(start, hi+1, power)
                indices={(threshold-v)//power for v in candidates}
                assert len(indices)==len(candidates)
                assert len(indices)*power<=x
                assert all((i+1)*power<=x for i in indices)
                count+=1
    return count


def prime_layer_checks():
    count = 0
    for exps in product(range(5), repeat=7):
        total = sum(e*a for e,a in enumerate(exps,1))
        slack = sum(exps)-int(total>0)
        first = sum(max(0,e-1)*a for e,a in enumerate(exps,1))
        second = sum(max(0,e-2)*a for e,a in enumerate(exps,1))
        assert first == max(total-1,0)-slack
        assert second >= max(total-2,0)-2*slack
        count += 1
    return count


def row(q, N):
    return (1-q**N)/(1-q)


def finite_model_checks():
    # Speeds a,b,c are integral multiples of a common -log q. Their
    # ratios are rational. The exact masses see all exponents up to N-1.
    rng=Random(17091)
    count=0
    for q, N in product([Q(1,2),Q(7,8),Q(99,100)], [1,3,7,13]):
        for _ in range(90):
            a0=rng.randint(1,4)
            c=rng.randint(0,5)
            n=rng.randint(1,12)
            a=a0
            P=Q(1)
            for i in range(n):
                b=rng.randint(1,a+c)
                w=rng.randint(1,4)
                factor=row(q**(a*w),N)/row(q**(b*w),N)
                assert factor<=Q(max(a,b),a)
                a=max(a,b)+rng.randint(0,2)
                P *= factor
                assert P<=Q(a,a0)
                assert P<=1+Q((i+1)*c,a0)
                count+=1
    return count


def credit_checks():
    # An exhaustive finite law on a couple of slots. Use rational
    # geometric ratios so that all terms, even in the tails, are exact.
    count = 0
    for p,r1,r2 in product((2,3,5),(Q(1,2),Q(2,3),Q(4,5)),(Q(1,5),Q(1,3))):
        w=(p,p*p)
        q=(r1,r2)
        center=sum(wi*r/(1-r) for wi,r in zip(w,q))
        proxy=sum(wi*wi*r/(1-r)**2 for wi,r in zip(w,q))
        for degree in (40,80,160,320):
            if center*10>3*degree or 320*proxy>3*degree**2:
                continue
            n=ceil(center/p)+1
            mass={}
            for i,j in product(range(n),repeat=2):
                x=w[0]*i+w[1]*j
                mass[x]=mass.get(x,Q(0))+q[0]**i*q[1]**j
            Z=sum(mass.values())
            assert sum(a*x for x,a in mass.items()) <= Z*center
            assert sum(a*(x-center)**2 for x,a in mass.items()) <= Z*proxy
            penalty={x:(x-center+Q(degree,16))**2/Q(13*degree,64)**2 for x in mass}
            avg=Q(0)
            for x,y in product(mass, repeat=2):
                credit=1-penalty[x]-penalty[y]
                assert credit <= int(9*max(x,y)<=4*degree)
                avg+=credit*mass[x]*mass[y]
                count+=1
            assert 20*avg>=7*Z**2
    return count


def numerical_checks():
    with localcontext() as ctx:
        ctx.prec=80
        for m in (10**16, 10**20+33, 2**100, 10**100, 2**2000):
            L=D(m).ln()
            k=D(ceil(L))
            theta,t=1-2/k,k.ln()/(6*k)
            alpha=(1-(4*k).ln()/L)/6
            assert alpha-1/D(m)>=1/D(8)
            assert 4/D(m)<=t<=1/D(60)
            # Upper bound on partition ratio multiplied by s.
            P=D(m)*(D(1)/4+2*(1+L)/k).exp()*(4/k)/(D(m)-2+4/k)
            assert P*k<44
            # Closed form of the infinite geometric upper bound for
            # all weak-output charges normalized by E.
            q=(-theta*(alpha-t-1/D(14))*6*L).exp()
            cost=P*(theta*t*6*L).exp()*(D('0.51')*t+q/10/(1-q))
            assert cost < D(396)/1250
            print(f"log M = {L:.5f}, k = {k}, s Z_*/Z <= {P:.6g}, weak cost/E <= {cost:.6g}")


if __name__=="__main__":
    print("Signed slot comparisons",signed_slots())
    print("Order, cutoff, and jet checks",order_checks())
    print("Stride and ticket tests",stride_checks())
    print("Prime-layer groupings",prime_layer_checks())
    print("Exact quadratic credit tests",credit_checks())
    print("Finite geometric prefix tests",finite_model_checks())
    numerical_checks()
    print("PASS")
