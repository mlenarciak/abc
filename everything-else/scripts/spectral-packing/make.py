#!/usr/bin/env python3
"""Prepare exact interpolation stencils and certify analytic error constants."""
from fractions import Fraction as Q
from math import comb,factorial,prod

# Fixed-point precision in the checker. A grid unit is 2^-44.
one=2**44
def dy(x):
    y=x*one
    return '{%d,%d}'%(y//1,-(-y//1))
def pc(n,sub,name):
    offsets=range(1-n//2,1+n//2)
    rows=[]
    for q in range(sub):
        # Bernstein coefficients on the subcell [q/sub,(q+1)/sub].
        for i in range(n):
            if q>0 and i==0:continue
            row=[]
            for j in offsets:
                pol=[1]
                for k in offsets:
                    if k==j: continue
                    a=q-k*sub
                    pol=[a*v+(a+1)*w for v,w in zip(pol+[0],[0]+pol)]
                val=Q(pol[i],comb(n-1,i)*prod((j-k)*sub for k in offsets if k!=j))
                row.append(val)
            assert sum(row)==1
            rows.append(row)
    print(name,len(rows),'max row norm',float(max(sum(map(abs,r)) for r in rows)))
    return ('const I %s[%d][%d]={\n'%(name,len(rows),n)+
       ',\n'.join('  {'+','.join(map(dy,r))+'}' for r in rows)+'\n};\n')
def atan(x):
    p=sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(25))
    return p-x**51/51,p
a,b=atan(Q(1,5));c,d=atan(Q(1,239))
plo=16*a-4*d;phi=16*b-4*c
assert 3<plo<phi<Q('3.1416')
assert int(plo*one)==int(phi*one)
print('pi',dy(plo))
# Uniform remainder bounds for exp(x) and exp(ix).
for x in [Q('0.8'),Q('0.5')]:
    assert 3*x**17/factorial(17)<Q(1,one)
# log(x) via 2 atanh at |t|<=1/3, terms j=0..15.
assert 2*Q(1,3)**33/(33*(1-Q(1,9)))<Q(1,one)
# The supremum over u in [0,1] of the interpolation nodal product.
def omega(n):return prod(Q(2*i+1,2)**2 for i in range(n//2))
def expup(x):return sum(Q(x)**i/factorial(i) for i in range(101))+2*Q(x)**101/factorial(101)
rth=7*expup(19)*omega(24)/22**24
rxi=2*expup(12)*omega(14)*(phi/64)**14
print('theta rem',float(rth),'xi rem',float(rxi))
assert rth<Q(2,10**6) and rxi<Q(1,10**6)
with open('coeff.inc','w') as f:
    f.write('const I pi='+dy(plo)+';\n')
    f.write('const I errth=%s,errxi=%s;\n'%(dy(rth),dy(rxi)))
    f.write(pc(24,1,'ang'))
    f.write(pc(14,4,'freq'))
