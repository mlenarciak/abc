\\ Independent checks for the quantitative trinomial cover.
\\ At a pure benchmark base, d need not be the minimum CRT choice.
\\ Test in characteristic zero and in every completion above 29.
default(realprecision,100);
rows=0; places=0; un=0; roots=0; labels=0;
run(d,h,A,p,m)={
  my(a=d-1,b=a/A,B,x0=p^m,f=x^d+d/(A*x0)*x-b,K,V,z,y,q,R,dv,W,L,n,l,m0);
  if(!ispower(b,h,&B) || d%h || A%p==0 || d%p==0 || a%p==0, error("bad params"));
  R=polresultant(f,deriv(f));
  if(R!=(-1)^a*d^d*a^a*(1+A*x0^d)/(A*x0)^d,error("resultant"));
  if(!polisirreducible(f),error("unexpected factorization ",[d,h,A,p,m]));
  my(scale=A*x0,g=scale^d*subst(f,x,x/scale));
  K=nfinit([g,[p]]); z=Mod(x,g)/scale; y=B/z^(d/h);
  if(norm(y)!=(-1)^((d-1)*(d/h)),error("normalization ",[d,h,A,p,m,norm(y)]));
  dv=divisors(h);
  V=idealprimedec(K,p);n=0;l=0;
  for(i=1,#V,
    q=V[i];places++;
    m0=idealval(K,z,q)/q.e;
    if(m0==m,n+=q.e*q.f, if(m0!=-m/a,error("Newton slope")); l+=q.e*q.f);
    if(m0<0,
      if(idealval(K,y,q)/q.e!=d*m/(a*h),error("local y"));
      for(j=1,#dv,
        W=if(j==1,1-y,subst(polcyclo(dv[j]),x,y));
        if(idealval(K,W-1,q)/q.e!=d*m/(a*h),error("simple contact"));
        labels++
      )
    )
  );
  if(n!=1 || l!=a,error("occupancy"));
  \\ Archimedean norm blocks. For each y specialization exactly one member
  \\ of the chosen cyclotomic partition is small.
  L=polroots(f);W=vector(#dv);
  for(i=1,d,
    my(u=B/L[i]^(d/h), vv=vector(#dv,j,abs(if(j==1,1-u,subst(polcyclo(dv[j]),x,u)))), jj);
    vecmin(vv,&jj); if(vv[jj]>1e-5,error("arch norm ",[d,jj,vv]));
    W[jj]++;roots++
  );
  if(W!=vector(#dv,i,(d/h)*eulerphi(dv[i])),error("arch blocks ",[d,h,W]));
  for(j=1,#dv,
    my(Z=if(j==1,1-y,subst(polcyclo(dv[j]),x,y)),N=abs(norm(Z)));
    while(gcd(numerator(N)*denominator(N),2*d*a*A*p)>1, N=numerator(N)*denominator(N)/gcd(numerator(N)*denominator(N),2*d*a*A*p));
    if(N!=1,error("support ",N));
    un++
  );
  rows++;
};
{
for(m=5,9,run(3,3,2,29,m);run(6,3,5,29,m));
for(m=6,7,run(10,5,9,29,m);run(15,15,14,29,m);run(21,21,20,29,m));
\\ Nontrivial B and a negative A.
run(6,3,-5,29,6);
run(10,5,-9,29,6);
run(15,3,112,29,6);
if([rows,places,un,roots,labels]!=[19,51,46,168,86],error("unexpected totals"));
print("PASS [root fields, finite places, cyclotomic norms, arch roots, contact orders] ",[rows,places,un,roots,labels]);
}
