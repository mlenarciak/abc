\\ Exact tests for cyclic projection, Frobenius depth, and primitive divisors.
\\ PARI/GP 2.15: gp -fq -s 256M frobenius_power_products.gp
check(ok,s="test")=if(!ok,error(s));
applypoly(K,s,u,Q)={
  my(z=1);
  for(j=0,poldegree(Q),
    z *= u^polcoef(Q,j);
    u = nfgaloisapply(K,s,u)
  );
  z
};
powlocal(K,I,u,n)={
  my(z=1);
  check(n>=0);
  u=lift(Mod(nfalgtobasis(K,u),I[1,1]));
  while(n>0,
    if(n%2, z=nfeltreduce(K,nfeltmul(K,z,u),I));
    n=n\2;
    if(n,u=nfeltreduce(K,nfeltmul(K,u,u),I))
  );
  nfbasistoalg(K,z)
};
\\ A generator with independent conjugates from one split-prime valuation.
basegen(K,qs)={
  my(L=#qs, M=matrix(L,2,i,j,if(j==1,qs[i],i==1)));
  my(b=nfbasistoalg(K,idealappr(K,M)));
  for(i=1,L,check(nfeltval(K,b,qs[i])==(i==1),"split support"));
  b
};
smallpair(p,n)={
  my(R=sqrtint(n),u);
  if(n==1,return([1,0]));
  for(v=1,R,
    u=((-p*v+R)%n)-R;
    if(abs(u)<=R,return([u,v]))
  );
  error("no pair")
};
stat=vector(12);
nte=0; ns=0; npair=0; nhigh=0;
testplace(K,qs,b,pr,s)={
  my(p=pr.p,f=pr.f,I=idealpow(K,pr,6),H=y^f-1,fs=factor(H)[,1]);
  my(F,G,d,beta,sigb,im,n,A,z,u,v,eta,Pmat,orb,gamma);
  stat[f]++;
  check(nfmodpr(K,nfgaloisapply(K,s,b),pr)==nfmodpr(K,b,pr)^p,"Frobenius");
  for(bit=1,2^#fs-1,
    F=prod(i=1,#fs,if(bittest(bit,i-1),fs[i],1));
    G=H\F;
    d=poldegree(F); check(F*G==H);
    beta=applypoly(K,s,b,G);
    check(applypoly(K,s,beta,F)==1,"annihilation");
    gamma=applypoly(K,s,beta,G);
    orb=vector(d); orb[1]=gamma;
    for(i=2,d,orb[i]=nfgaloisapply(K,s,orb[i-1]));
    Pmat=matrix(#qs,d,i,j,nfeltval(K,orb[j],qs[i]));
    check(matrank(Pmat)==d,"projected rank");
    im=nfmodpr(K,beta,pr); n=fforder(im);
    check(subst(F,y,p)%n==0,"residue order");
    sigb=nfgaloisapply(K,s,beta);
    A=nfeltval(K,beta^p/sigb-1,pr);
    check(A>=1 && A<=3,"precision limit");
    check(nfeltval(K,powlocal(K,I,beta,n)-1,pr)==A,"primitive depth");
    for(j=0,2,
      z=powlocal(K,I,beta,n*p^j);
      check(nfeltval(K,z-1,pr)==A+j,"lifted principal depth");
      check(nfeltval(K,z^p/nfgaloisapply(K,s,z)-1,pr)==A+j,"twisted depth");
      for(i=1,d,
        z=powlocal(K,I,orb[i],n*p^j);
        check(nfeltval(K,z-1,pr)>=A+j,"orbit lower bound")
      );
      nhigh++
    );
    if(d==1,
      eta=-polcoef(F,0);
      check(sigb==beta^eta && (p-eta)%n==0,"sign case");
      ns++,
      [u,v]=smallpair(p,n);
      check(max(abs(u),abs(v))^2<=n && (u+p*v)%n==0,"short relation");
      z=beta^u*sigb^v;
      check(z!=1 && nfeltval(K,z-1,pr)>=A,"short depth");
      npair++
    );
    nte++
  )
};
runfield(pol,qmax,pmax)={
  my(K=nfinit(pol),D=poldegree(pol),G=galoisinit(K),qs,b,s,pr,p0);
  forprime(q=5,qmax,if(#idealprimedec(K,q)==D,p0=q;break));
  check(p0>0,"split q");
  qs=idealprimedec(K,p0);
  b=basegen(K,qs);
  forprime(p=5,pmax,
    if(K.disc%p==0 || nfeltnorm(K,b)%p==0,next);
    for(i=1,#idealprimedec(K,p),
       pr=idealprimedec(K,p)[i];
       s=galoispermtopol(G,idealfrobenius(K,G,pr));
       testplace(K,qs,b,pr,s)
    )
  );
  print("Field ",pol,", split base ",p0,", cumulative ",nte)
};
{iferr(
runfield(polcompositum(x^3-2,x^2+x+1)[1],100,47);
runfield(polcompositum(x^4-2,x^2+1)[1],100,37);
runfield(polcyclo(7),100,29);
runfield(polcyclo(11),100,19);
check(ns>0 && npair>0 && nte==ns+npair && nhigh==3*nte,"coverage");
print("Frobenius orders: ",stat);
print("PASS projected classes ",nte,", signed ",ns,", paired ",npair,", lifted ",nhigh);
,failure,print(failure);quit(1))}
