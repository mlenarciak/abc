\\ Exact checks for Paper 21. All roots and all cyclotomic branches.
\\ PARI/GP 2.15, run with gp -q trinomial_kummer.gp
strip(z,b)={if(!z,error("unexpected zero"));my(m=gcd(z,b));while(m>1,z=z/m;m=gcd(z,b));z};
mass(z)=abs(numerator(z)*denominator(z));
sample=0; branches=0; fields=0; contacts=0; squares=0; nontrivial=0; notcoprime=0;
runK(c,b,J,g,m,C,x0,full=1)={
  my(e=c-b,j=J/g,epsilon=sign(C)^(j*c)*sign(x0)^(e*m));
  my(t=(b/c)^(b*m)*abs(C)^(j*c)*abs(x0)^(e*m),X=epsilon*t^g);
  my(kappa=e/(c*x0),disc0=(-1)^(c*(c-1)/2)*c^c*kappa^(c-1));
  my(f=x^c-y^j*x^b+kappa,Z=(b/c)^b*y^(j*c)*x0^e);
  my(U=divisors(g),I=divisors(j),D=1,G=1,used=1,bad=2*e*m*g*c*b*mass(C)*mass(x0));
  if(e<=0||b<=0||gcd(b,c)!=1||e%J||J%g||J%2==0||!issquarefree(J)||gcd(m,c*j)!=1||m%2==0||X==1,error("admissibility"));
  if(poldisc(f)!=disc0*(1-Z),error("discriminant"));
  if(deriv(f,x)!=x^(b-1)*(c*x^e-b*y^j),error("derivative"));
  if((1-(y*x^(-e/j))^j)*x^c!=f-kappa,error("contact factor"));
  sample++;
  for(i=1,#U,
    my(a=U[i],ph=eulerphi(a),P=subst(polcyclo(a),x,y^m/C)*C^ph);
    my(Na=if(a==1,1-epsilon*t,subst(polcyclo(a),x,epsilon*t)));
    my(wt=strip(abs(numerator(Na)),bad),ff,fd,F=1);
    branches++;
    D*=Na;
    if(gcd(used,wt)!=1,error("overlapping supports"));
    used*=wt;
    if(Mod(Z^m/epsilon/t,P)^a!=1,error("lifting"));
    if(polresultant(P,1-Z,y)!=Na,error("Kummer norm"));
    if(polresultant(P,poldisc(f),y)!=Na*disc0^(m*ph),error("discriminant allocation"));
    if(a>1 && j>1,nontrivial++);
    for(i0=1,#I,
      my(l=I[i0],phi=polcyclo(l),r=l==1,wt0,H0);
      H0=x^(e/j*eulerphi(l))*subst(phi,x,y/x^(e/j));
      if(r,H0=-H0);
      wt0=polresultant(P,polresultant(f,H0,x),y);
      if(!wt0||strip(mass(wt0),bad)!=1,error("contact support"));
      contacts++);
    if(!full,next);
    ff=polresultant(P,f,y);
    if(poldegree(ff)!=c*m*ph || !poldisc(ff),error("root algebra degree"));
    fd=factor(ff);
    for(w=1,matsize(fd)[1],fields++;F*=abs(nfdisc(fd[w,1]*denominator(fd[w,1]))));
    if(strip(F,bad)!=core(wt),error("field parity ",[c,b,J,g,m,C,x0,a,F,wt]));
    G*=strip(F,bad);
    if(wt>1,
      my(fac=factor(wt));
      for(w=1,matsize(fac)[1],
         my(p=fac[w,1],R=fac[w,2],f0=Mod(1,p)*ff);
         if(poldegree(gcd(f0,deriv(f0)))!=1,error("unique double root"));
         if(valuation(poldisc(ff),p)!=R,error("discriminant order"));
         if(valuation(F,p)!=R%2,error("parity"));
         squares+=R>=2)));
  if(D!=1-X,error("product of branches"));
  if(full&&G!=core(strip(abs(numerator(1-X)),bad)),error("field total"));
  if(gcd(m,g)>1,notcoprime++)
};
{
for(k=1,5,
  my(v=[[4,1,3],[5,2,3],[7,4,3],[8,3,5],[9,2,7]][k]);
  for(i=1,4,runK(v[1],v[2],v[3],if(i>2,v[3],1),1,(-1)^i,if(i%2,1/2,2),i<=2||k<=3)));
runK(4,1,3,1,1,-1,-16);
runK(4,1,3,1,1,1,5);
runK(4,1,3,1,5,-2,1);
runK(4,1,3,3,3,-2,1);
for(i=1,4,runK(16,1,15,[1,3,5,15][i],1,(-1)^i,2,i<3));
runK(16,1,15,3,3,-1,1,0);
runK(25,4,21,3,3,1,-1,0);
if([sample,branches,contacts,fields]!=[30,48,72,30]||!squares||!nontrivial||!notcoprime,error("missing coverage"));
print("PASS ",sample," covers, ",branches," Kummer branches, ",contacts," contact supports, ",fields," fields, ",squares," repeated primes, ",nontrivial," mixed branches, ",notcoprime," cases gcd(m,g)>1")
}
