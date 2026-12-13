\\ Exact PARI/GP checks for the fixed-support cover. Standard library only.
\\ Tests the entire root algebra, including reducible specializations.
killbad(z,b)={my(m=gcd(z,b));while(m>1,z=z/m;m=gcd(z,b));z};
sp(z)=abs(numerator(z)*denominator(z));
samples=0; fields=0; contacts=0; ram=0; squares=0; reducible=0;
runcover(d,h,B,t,full=1)={
  my(a=d-1,A=a/B^h,X=A*t^d,f=x^d+d/(A*t)*x-B^h,z=Mod(x,f));
  my(M=2*d*a*sp(B)*sp(t),D0=1+X,y0=B/z^(d/h),I=divisors(h),wt,F,pr,fd,Z,prodZ=1);
  if(d%h || h<2 || !B || !t || !D0,error("admissibility"));
  if(f-x*deriv(f)/d!=a*(x-t)/(A*t),error("critical root"));
  if(subst(deriv(f),x,t)!=d/(A*t)*(1+X),error("critical value"));
  if(poldisc(f)!=(-1)^(d*(d-1)/2+d-1)*d^d*a^a*(1+X)/(A*t)^d,error("discriminant"));
  if(1-y0^h!=-d/(A*t*z^(d-1)),error("normalized contact"));
  for(i=1,#I,
    Z=if(i==1,1-y0,subst(polcyclo(I[i]),x,y0));
    prodZ*=Z;
    if(full && killbad(sp(norm(Z)),M)!=1,error("support"));
    contacts++);
  if(prodZ!=1-y0^h,error("product"));
  samples++;
  if(!full,return());
  wt=killbad(abs(numerator(D0)),M);
  fd=factor(f);
  reducible += matsize(fd)[1]>1;
  F=1;
  for(i=1,matsize(fd)[1],
    fields++;
    F*=abs(nfdisc(fd[i,1]*denominator(fd[i,1]))));
  if(killbad(F,M)!=core(wt),error("field discriminant ",[d,h,B,t,F,wt]));
  pr=factor(wt);
  for(i=1,matsize(pr)[1],
    my(p=pr[i,1],e=pr[i,2],f0=Mod(1,p)*f);
    if(gcd(f0,deriv(f0))/pollead(gcd(f0,deriv(f0)))!=Mod(1,p)*(x-t),error("unique double root ",[d,h,B,t,p,f0,gcd(f0,deriv(f0))]));
    if(valuation(F,p)!=e%2,error("parity"));
    ram += e%2;
    squares += e>=2)
};
{
for(i=1,6,
  my(d=[3,5,7,10,15,21][i]);
  for(j=1,8,
    my(B=[1,1,-1,1,1,1/2,1,-1][j],t=[1,2,2,3/2,-1,1/3,4,1][j]);
    if(d==21 && denominator(B)>1,next);
    runcover(d,d,B,t)));
runcover(3,3,1,-3/7);
runcover(3,3,1,-1/3);
for(j=1,40,runcover(3,3,1,j));
for(j=1,10,runcover(15,5,1,j));
print("Fields tested ",fields,", reducible cases ",reducible,", exactly ramified good primes ",ram,", repeated prime powers ",squares);
if(!squares,error("no repeated primes tested"));
\\ Full polynomial identities in degree 170.  No factorization of 169*29^170+1 assumed.
runcover(170,170,1,29,0);
for(i=1,3,
  my(p=[61,89,1381][i],f0=Mod(1,p)*(x^170+170/(169*29)*x-1));
  if(gcd(f0,deriv(f0))/pollead(gcd(f0,deriv(f0)))!=Mod(1,p)*(x-29),error("benchmark double root")));
print("PASS ",samples," covers, ",contacts," contacts, n=85 polynomial and three local double roots")
}
