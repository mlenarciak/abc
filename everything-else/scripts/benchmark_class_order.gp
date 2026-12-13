\\ Finite checks of ideal factorization and class order for the 29 family.
\\ Run with gp -fq -s 256M benchmark_class_order.gp.
default(realprecision,100);
{
  my(U,D,Y,lam,K,F,pv,e,H,u,f);
  for(n=1,12,
     U=13*29^n;
     f=core(U^2+1,1); D=f[1]; Y=f[2];
     if(D%8!=2 || D*Y^2!=U^2+1 || !issquarefree(D),error("square part"));
     lam=Mod(U+Y*x,x^2-D);
     if(norm(lam)!=-1 || norm(1+lam)!=2*U || norm(1-lam)!=-2*U,error("norm"));
     K=if(n<=6,bnfinit(x^2-D),nfinit(x^2-D));
     if(K.disc!=4*D,error("discriminant"));
     pv=idealprimedec(K,29);
     if(#pv!=2,error("29 unsplit"));
     if(idealval(K,1+lam,pv[1])==0,pv=Vecrev(pv));
     if(idealval(K,1+lam,pv[1])!=n || idealval(K,1+lam,pv[2])!=0,error("+ valuations"));
     if(idealval(K,1-lam,pv[1])!=0 || idealval(K,1-lam,pv[2])!=n,error("- valuations"));
     if(n>6,next());
     if(n<=3 && bnfcertify(K)!=1,error("certification"));
     e=bnfisprincipal(K,pv[1],0);
     H=1;
     for(i=1,#e,H=lcm(H,K.cyc[i]/gcd(e[i],K.cyc[i])));
     if(K.no%H,error("class exponent"));
     if(abs(K.reg-log(U+sqrt(U^2+1)))>1e-30,error("regulator"));
     print([n,Y,D,H,K.no]);
  );
  print("PASS 12 norm and ideal controls, six class orders and regulators. bnfcertify on n<=3 only.");
}
