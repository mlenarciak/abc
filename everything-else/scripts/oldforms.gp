\\ Full weight-two cusp spaces at N, all degeneracy shifts at NQ, coprime Q.
{
my(levels=[11,37,44], aux=[1,2,3,4,5,6,9,10,15], cnt=0);
for(i=1,#levels,
  my(N=levels[i], S=mfinit([N,2],1), basis=mfbasis(S), d=#basis);
  for(j=1,#aux, my(Q=aux[j]); if(gcd(N,Q)>1,next);
    my(ds=divisors(Q), r=#ds,H=mfdim([N*Q,2],1),B=mfsturm([N*Q,2]));
    my(cs=apply(f->mfcoefs(f,B),basis), plate=matrix(B,r*d,h,z,
        my(e=ds[1+(z-1)%r], f=1+(z-1)\r); if(h%e,0,cs[f][1+h/e])));
    if(matrank(plate)!=d*r || H<d*r,error("old-basis rank"));
    cnt++; if(N==37,print([N,Q,d,r,H,r/H]));
  );
);
my(N=37,V=mfeigenbasis(mfinit([N,2],0)),B=mfsturm([N,2]));
my(a=mfcoefs(V[1],B),b=mfcoefs(V[2],B));
if(#V!=2 || a==b || a[2]!=1 || b[2]!=1 || content(a-b)!=2,error("level-37 congruence"));
print("old-block ranks=",cnt,", level-37 universal Sturm bound=",B,", congruence depth v2=",valuation(content(a-b),2));
}
