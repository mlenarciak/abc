\\ Exact checks for Note 86. No input files or precomputed factorizations.
default(factor_proven,1);
simple(t) = x^4-t*x^3-6*x^2+t*x+1;
outside(Y,D) = {my(s=core(Y));s/gcd(s,D)};
radical(m) = {my(a=factor(m));prod(i=1,matsize(a)[1],a[i,1])};
require(b,why,params) = if(!b,error(why," ",params));
Qbnf=bnfinit(y);
fieldverify(d,r,w,eta,t,n,explicitcond) = {
  my(K=nfinit(y^2-d),D=4*d,F=simple(4*t),W=outside(w,d),f=8*d*W,
     E=x^2-2*w*r*eta,disc=nfdisc(F),rel=rnfdisc(K,E)[1],
     f2=idealprimedec(K,2)[1],data=[d,w,t,n]);
  require(d%8==2 && w%2==1 && t%2==1,"parity",data);
  require(t^2+1==d*w^2 && eta==t+w*r,"Pell",data);
  require(polisirreducible(F),"irreducibility",data);
  require(idealval(K,rel,f2)==5,"dyadic exponent",data);
  require(valuation(disc,2)==11,"absolute dyadic exponent",data);
  require(idealnorm(K,rel)==32*(d/2)*W^2,"norm of relative discriminant",data);
  require(disc==D^2*idealnorm(K,rel) && disc==D*f^2,"absolute discriminant",data);
  if(explicitcond,
    my(ray=rnfconductor(Qbnf,F,2)[1]);
    require(ray[1][1,1]==f && ray[2]==[0],"direct conductor",data)
  );
  f
};
traceverify(u,n,explicitcond) = {
  my(N=u^2+1,pair=core(N,1),d=pair[1],a=pair[2],r=Mod(y,y^2-d),
     eps=u+a*r,eta=eps^n,t=polcoef(lift(eta),0),w=polcoef(lift(eta),1),
     S=w/a,C=outside(S,N),D=gcd(n,N),f1=8*d*outside(a,d),
     fn=fieldverify(d,r,w,eta,t,n,explicitcond),data=[u,n,C,f1,fn],L=factor(n));
  if(n==1,require(S==1 && fn==f1,"base",data);return(data));
  if(u==1 && n==7, require(S==169 && fn==f1,"Pell exception",data);return(data));
  require(C>=2*n-1 && (D==1 || C>=8*n+1),"outside bound",data);
  require(fn*radical(D)>=f1*C,"conductor loss",data);
  my(twist=1);
  for(i=1,matsize(L)[1],
    my(l=L[i,1],e=L[i,2]);
    if(N%l==0,require(valuation(S,l)==e,"old-prime multiplicity",data));
    if(a%l==0 && d%l && e%2,twist*=l^((-1)^valuation(a,l)))
  );
  require(fn==f1*C*twist,"exact conductor ratio",data);
  require(fn>=5*f1 && (D==1 || fn>8*f1),"conductor gap",data);
  require((fn==5*f1)==(n==3 && (4*u^2+1)%5==0 && issquare((4*u^2+1)/5)),"equality",data);
  for(i=1,matsize(L)[1],
    my(l=L[i,1],P=l^L[i,2],h=n/l,epsh=lift(eps^h),Uh=polcoef(epsh,0),
       Sh=polcoef(epsh,1)/a,M=Uh^2+1,H=S/Sh,B=if(M%l==0,H/l,H),Q=factor(B),oddcount=0);
    require(type(B)=="t_INT" && !issquare(B) && gcd(B,M*l)==1,"nonsquare quotient",data);
    if(M%l==0,require(l%4==1 && B%8==1 && B%l==1,"special quotient residue",data));
    for(k=1,matsize(Q)[1],
      my(q=Q[k,1]);
      require(q%4==1 && (q-kronecker(N,q))%P==0,"rank",data);
      if(Q[k,2]%2,oddcount++;require(C%q==0,"valuation transfer",data))
    );
    require(oddcount>0,"empty witness",data);
    if(M%l==0 && oddcount==1,require(core(B)%(8*P)==1,"single witness",data))
  );
  data
};
removedverify(u,g) = {
  my(N=u^2+1,m=N/g^2,pair=core(m,1),d=pair[1],f=pair[2],K=nfinit(y^2-d),
     r=Mod(y,y^2-d),eps=u+g*f*r,P=x^4-4*g*m*x^2+4*m,R=x^2-2*f*r*eps,
     D=rnfdisc(K,R)[1],c=8*d*outside(f,d),data=[u,g,d,f]);
  require(idealval(K,D,idealprimedec(K,2)[1])==5,"removed dyadic exponent",data);
  require(nfdisc(P)==4*d*c^2 && nfdisc(P)==(4*d)^2*idealnorm(K,D),"removed discriminant",data);
  require(rnfconductor(Qbnf,P,2)[1][1][1,1]==c,"removed direct conductor",data);
  print("Cofactor field ",data," conductor ",c)
};
runall() = {
  my(count=0,rcount=0);
  forstep(u=3,41,2,forstep(n=1,15,2,
    my(explicitcond=n<=7);
    traceverify(u,n,explicitcond);count++;rcount+=explicitcond
  ));
  print("Pell-index comparisons ",count,", including ",rcount," direct conductor calls");
  for(i=1,7,
    my(a=[[19,3],[43,5],[43,25],[7,7],[1,7],[13,17],[13,21]][i]);
    print("[U, n, C, f_1, f_n] = ",traceverify(a[1],a[2],1))
  );
  removedverify(43,5);
  removedverify(13*29^3,5);
  removedverify(13*29^3,25);
  removedverify(13*266705269,3229937);
  print("All conductor and discriminant checks passed")
};
iferr(runall(),E,print(E);quit(1));
