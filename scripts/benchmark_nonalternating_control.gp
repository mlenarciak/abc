need(ok, msg) = if(!ok,error(msg));

/* The convergent before the first closing 2t gives [length, numerator, denominator]. */
ordinary(N) = {
  my(t=sqrtint(N), r=0, q=1, a=t, x=t, xp=1, y=1, yp=0, z, k=0);
  while(1,
    r=a*q-r; q=(N-r^2)/q; a=(t+r)\q; k++;
    if(a==2*t, return([k,x,y]));
    z=a*x+xp; xp=x; x=z; z=a*y+yp; yp=y; y=z;
  );
};

check() = {
  my(a=104863605600,r=422994,h=17,F=1+a*r,w=[a,a*F^3,a*F,a*F^2]);
  my(H=matid(2),S,t=(a*F^4+r)/2,m=t^2+F^4,p0,U,p,N,Delta,Q,base,scaled,e);
  for(j=1,4, H=H*[w[j],1;1,0]);
  S=H*H~; p0=S[1,1]; U=t*p0+S[1,2]; p=p0/h; N=h^2*m; Delta=N-sqrtint(N)^2;
  need(p0%h==0 && isprime(h) && isprime(p),"prime scaled denominator");
  need(a>=h && F%h==1 && valuation(F,43)==1,"independent prime powers in the gap");
  need(sqrtint(N)==h*t && Delta==h^2*F^4,"scaled first complete denominator");
  need(gcd(valuation(Delta,h),valuation(Delta,43))==2 && issquare(Delta),"largest power exponent is two");
  need(U^2+1==N*p^2 && U^3<p^4,"Pell identity and strong size inequality");
  Q=m/(2*5*1801);
  need(type(Q)=="t_INT" && isprime(1801) && Q>1801 && isprime(Q) && m%4==2,"squarefree base radicand with maximal order Z[sqrt m]");
  base=ordinary(m); scaled=ordinary(N);
  need(base==[9,U,p0] && scaled[2]==U && scaled[3]==p && scaled[1]%2==1,"ordinary minimal negative convergents");
  e=quadunit(4*m);
  need(norm(e)==-1 && trace(e)==2*U && component(e,3)==p0,"fundamental unit in maximal order");
  need((U-13*29^739)%75400==0 && 13*29^227<U && U<13*29^483 && valuation(U,29)==1,"benchmark residue, absolute size, and distinct trace");
  print("Lengths ",[base[1],scaled[1]],", decimal digits of U,p,Q ",[logint(U,10)+1,logint(p,10)+1,logint(Q,10)+1],", gap valuations at 17,43 ",[valuation(Delta,17),valuation(Delta,43)],", residue mod 75400 ",U%75400);
};

iferr(check(), err, print(err); quit(1));
