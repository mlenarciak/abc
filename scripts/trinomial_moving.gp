\\ Unrestricted moving numerator. GP arithmetic, local root lifts, no remote data.
stripM(z,b)={my(m=gcd(z,b));while(m>1,z=z/m;m=gcd(z,b));z};
mass(z)=abs(numerator(z)*denominator(z));
samples=0; launches=0; checks=0; contacts=0;
runmoving(d,h,B,s,t)={
  my(a=d-1,A=a/B^h,r=d/h,J=divisors(h),c=J[2]);
  my(u=s*t^a,f=x^d+d/(A*u)*x-B^h,z=Mod(x,f),w=B/z^r,C,L,bad,Z,M);
  if(d%h || h<2 || !B || !s || gcd(t,2*d*a*mass(B)*mass(s))>1,error("admissibility"));
  bad=2*d*a*mass(B)*mass(s)*h;
  if(f-x*deriv(f)/d!=a*(x-u)/(A*u),error("critical root"));
  if(1-w^h!=-d/(A*u*z^a),error("product"));
  samples++;
  C=subst(polcyclo(c),x,w)/subst(polcyclo(c),x,1);
  for(i=3,#J,
    my(j=J[i],W=subst(polcyclo(j),x,w)/subst(polcyclo(j),x,1));
    Z=norm(W)^eulerphi(c)/norm(C)^eulerphi(j);
    if(stripM(mass(Z),bad)!=1,error("norm includes a new prime"));
    contacts++);
  M=factor(t);
  for(i=1,matsize(M)[1],
    my(p=M[i,1],k=M[i,2],b=u/p^(a*k),P=x^d+d/(A*b)*x-B^h*p^(k*d));
    if(p^((k*d))*subst(f,x,x/p^k)!=P,error("local scaling"));
    my(G=Mod(1,p)*P);
    if(poldegree(gcd(G,deriv(G)))!=0,error("ramification"));
    if(subst(G,x,0)!=0,error("unlifted branch"));
    launches++;
\\ At every nonzero residual root U, w=B*p^(kr)/U^r is small.
    \\ At the zero branch one substitution lifts past precision 2kd.
    my(N=p^(2*k*d+5),U=Mod(A*b/d,N)*B^h*p^(k*d));
    if(subst(P,x,U)!=0 || valuation(lift(U),p)!=k*d,error("Hensel lift"));
    my(wh=B*(p^k/lift(U))^r);
    if(valuation(wh,p)!=-r*a*k,error("moving valuation"));
    for(j=2,#J,
       my(l=J[j],F=polcyclo(l),Phi=subst(F,x,wh));
       if(valuation(subst(F,x,1),p)!=0,error("normalization support"));
       if(valuation(Phi,p)!=-eulerphi(l)*r*a*k,error("degree alignment"));
       if(valuation(subst(F,x,B*p^(k*r)),p),error("other branch"));
       checks++))
};
{
for(i=1,6,
  my(d=[6,10,15,21,30,35][i]);
  for(j=1,4,runmoving(d,d,[1,1,-1,1][j],[1,1/2,1,-2][j],[11,13,11^2,11*13][j])));
runmoving(30,15,2,1/3,11*13);
print("PASS ",samples," moving covers, ",contacts," norm supports, ",launches," separable reductions and zero-branch lifts, ",checks," local cyclotomic valuations")
}
