\\ Independent descending-block verifier for Note 85
default(factor_proven,1);
V(u,n) = if(n==0,0,([2*u,1;1,0]^(n-1))[1,1]);
A(u,n) = V(u,n+1)-u*V(u,n);
check(ok,s,data) = if(!ok,error(s," ",data));
rankq(u,n,q) = {fordiv(n,j,if(V(u,j)%q==0,return(j))); error("no rank ",[u,n,q])};
ext(u,n) = {my(R=core(V(u,n)));R/gcd(R,u^2+1)};
stats=vector(21);
primeblock(u,l,a) = {
  my(N=u^2+1,prodR=1,rhs=l^(a*(a+1)),P,R,info);
  stats[3]++;
  for(j=1,a,
    P=l^j; info=[u,l,j];
    my(h=P/l,x=A(u,h),M=x^2+1,H=V(x,l),B=if(N%l,H,H/l),Q=factor(B));
    check((M%l==0)==(N%l==0) && M==N*V(u,h)^2,"radicand",info);
    check(H*V(u,h)==V(u,P) && gcd(B,M*l)==1,"layer",info);
    check(H%8==(1+u^2*(l^2-1)/2)%8,"mod eight",info);
    R=1;
    for(k=1,matsize(Q)[1],
      my(q=Q[k,1]);
      check(isprime(q) && rankq(u,P,q)==P && q%4==1 && q%P==kronecker(N,q)%P,"order",info);
      if(Q[k,2]%2,R*=q)
    );
    stats[4]++;
    if(R==1,
      check(P==7 && u==1 && B==169,"missing rank seven",info);
      stats[5]++,
      if(isprime(R),
        stats[6]++;
        my(q=R,E=0,T=0);
        for(r=1,P-1,
          my(k=if(r%2,r,r+P),e=gcd(k,P),v=V(u,k)/V(u,e),sign=kronecker(V(u,k),q),
             tr=kronecker(V(u,2*k+P),q)*sign);
          check(sign==if(N%l,kronecker(l,V(u,e)),kronecker(v,l)),"symbol transfer",info);
          check(tr==if(N%l,1,kronecker(2,l)),"trace transfer",info);
          T+=tr; E+=sign; stats[7]++
        );
        T+=kronecker(2,q);
        check(T^2+E^2<=q,"two scalar moments",info);
        if(N%l,
           check(E>=P-2*P/l+1 && T>=P-2,"determinant and trace bounds",info);
           if(kronecker(N,q)==1,stats[8]++,stats[9]++),
           check(q%P==1 && E==0,"split",info);
           my(s=kronecker(2,l));
           check(q*(P+2)>=P^3+2*(P+s)^2,"split sign estimate",info);
           if(s==kronecker(2,q),
              stats[10]++;check(q>=2*P^2+1,"subgroup polynomial",info),
              stats[11]++)
        );
        check(q>=P^2 || (q==5 && P==3 && u%2),"single prime cost",info),
        check(5*R>=9*P^2,"two primes",info);stats[12]++
      )
    );
    prodR*=R
  );
  check(prodR==ext(u,l^a),"pure powers",info);
  if(u==1 && l^a==7,check(prodR==1,"seven",info),
    if(l^a==3 && prodR==5,check(issquare(V(u,3)/5),"three",info);stats[13]++,
       check(prodR>=rhs,"pure block cost",info);
       if(l%8==1 || l%8==7,check(5*prodR>=9*rhs,"pure bonus",info);stats[14]++)
    )
  );
  return(prodR)
};
verify(u,n) = {
  my(F=factor(n),t=matsize(F)[1],order=vector(t,k,t+1-k),h=1,C=1,L=1,G=1,info=[u,n]);
  stats[1]++;
  if(u%2==0,stats[2]++);
  if(u==1 && t>1 && F[t,1]==7 && F[t,2]==1,
     order=concat(vector(t-1,k,t-k),[t]);stats[15]++);
  for(j=1,t,
    my(l=F[order[j],1],a=F[order[j],2],k=l^a,x=A(u,h),R);
    check(gcd(k,V(u,h))==1,"coprimality at insertion",info);
    check(gcd(V(x,k),V(u,h))==1,"no collisions",info);
    R=primeblock(x,l,a);
    check(C*R==ext(u,h*k),"block product",info);
    if(k==3 && R==5,
       check(u%3 && (u^2+1)%5 && V(u,h)%5,"loss hypotheses",info);
       fordiv(h,e,check(kronecker(2,e)==1 && kronecker(5,V(u,e))==1,"forced signs",info));
       if(h>1,check(5*C>=9*L,"loss compensation",info));
       if(n>3,stats[16]++)
    );
    if(h>1,stats[17]++);
    C*=R;L*=l^(a*(a+1));h*=k;
    if((u^2+1)%l==0,G*=l^(a*(a+1)))
  );
  check(h==n && L>=n^2 && C>=G,"endpoint",info);
  check((C<L)==((n==3 && V(u,3)%5==0 && issquare(V(u,3)/5)) || (n==7 && u==1)),"exceptions",info);
  if(n==3*5^valuation(n,5) && n>3,stats[18]++);
  if(u==1 && n==49,stats[19]++);
  if(u==1 && n==21,stats[20]++);
  if(u==1 && n==105,stats[21]++)
};
runall()={
  for(u=1,201,forstep(n=1,91,2,if(V(u,n)>10^35,break);verify(u,n)));
  for(i=1,4,verify(1,[105,125,147,175][i]));
  check(prod(i=1,4,stats[17+i])>0,"coverage",stats);
  check(isprime(293) && isprime(40710764977973),"forty-nine primes",49);
  check(V(1,49)==13^2*293*40710764977973,"forty-nine product",49);
  for(q=2,784,if(isprime(q) && q%4==1 && (q%49==1 || q%49==48),
    check(40710764977973%q,"small rank 49 candidate",q)));
  for(i=1,2,
    my(P=[3,5][i],q=[13,41][i],g=[3,10][i]);
    check(znorder(Mod(g,q))==P && q<2*P^2+1,"misaligned counterexample size",q);
    for(j=1,P-1,check(kronecker(1+g^j,q)==-kronecker(2,q),"misaligned signs",q))
  );
  print("Pairs, even U, blocks, powers: ",stats[1..4]);
  print("Missing seven, sole witnesses, transfers: ",stats[5..7]);
  print("Unramified split and inert cases: ",stats[8..9]);
  print("Ramified aligned and misaligned signs: ",stats[10..11]);
  print("Multiple witnesses, three-loss blocks, bonus blocks: ",stats[12..14]);
  print("Reordered, anomalous 3 at composite, nontrivial insertions: ",stats[15..17]);
  print("3*5^a, (1,49),(1,21),(1,105): ",stats[18..21]);
  print("All descending Lucas controls passed")
};
iferr(runall(),E,print(E);quit(1));
