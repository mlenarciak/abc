\\ Exact transfer from elliptic curves to primitive, integral cubic traces.
\\ The models are generated here. No elliptic curve database is required.
without23(n) = n / (2^valuation(n,2) * 3^valuation(n,3));
trace_control(ainv) = {
  my(E0=ellinit(ainv),T='T);
  if(#E0==0,return(0));
  my(E=ellminimalmodel(E0),N=ellglobalred(E)[1],c=E.c4,h=E.c6);
  my(t=12*T+E.b2);
  if(t^3-3*c*t-2*h!=432*(4*T^3+E.b2*T^2+2*E.b4*T+E.b6),error("2-torsion polynomial"));
  my(s=1,primes=factor(abs(E.disc)*6)[,1]);
  for(i=1,#primes,
    my(p=primes[i],e=min(if(c,valuation(c,p)\2,+oo),if(h,valuation(h,p)\3,+oo)));
    if(e>if(p==2,3,if(p==3,2,1)),error("model scaling"));
    s*=p^e
  );
  my(X=c/s^2,Y=h/s^3,k=Y^2-X^3);
  if(k*s^6!=-1728*E.disc || denominator([X,Y,k])!=1,error("Mordell data"));
  my(f=T^3-3*X*T-2*Y,del=poldisc(f),der=deriv(f),fac=factor(f)[,1]);
  if(del!=-108*k,error("cubic discriminant"));
  my(g=0,D=1,v=Mod(del,f)/Mod(der,f));
  if(trace(v)!=0 || abs(norm(v))!=del^2,error("trace or norm"));
  if(v^2!=Mod(del*(12*X-3*T^2),f),error("square of root difference"));
  for(i=1,#fac,
    my(u=Mod(lift(v),fac[i]),z=0);
    if(poldegree(fac[i])==1,z=polcoef(lift(u),0),
      my(K=nfinit(fac[i]));
      D*=K.disc;z=gcd(nfalgtobasis(K,u))
    );
    if(type(z)!="t_INT",error("integrality ",[ainv,z,type(z),fac[i]]));
    g=gcd(g,z)
  );
  my(M=abs(norm(v/g)),R=1);
  if(type(M)!="t_INT",error("primitive norm"));
  my(supp=factor(M)[,1]);
  for(i=1,#supp,if(D%supp[i],R*=supp[i]));
  D=abs(D);
  if(without23(N)%without23(D*R),error("conductor support"));
  my(d=if(#fac==3,1,if(#fac==2,2,if(issquare(del),3,6))));
  if(d==6,
    my(L=polcompositum(f,T^2-core(del))[1],DL=abs(nfdisc(L)));
    if(DL!=D^2*abs(quaddisc(del)) || DL>D^3,error("splitting field"))
  );
  d
};
{
my(cases=vector(6),long=[
  [0,-1,1,-10,-20],[0,0,1,-1,0],[1,1,1,-10,-8],
  [1,0,1,-6,9],[0,-1,0,-2,1],[0,0,1,0,-7],
  [0,1,0,-2,-1],[0,0,0,-432,8208]
]);
for(i=1,#long,my(d=trace_control(long[i]));if(d,cases[d]++));
for(a=-18,18,for(b=-18,18,
  my(d=trace_control([0,0,0,a,b])); if(d,cases[d]++)
));
if(vecmin([cases[1],cases[2],cases[3],cases[6]])==0,error("coverage"));
print("Cubic trace, conductor and field checks by degree 1, 2, 3, 6: ",
      [cases[1],cases[2],cases[3],cases[6]]," (",vecsum(cases)," models).");
}
