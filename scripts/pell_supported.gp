\\ Note 84. Exact supported-index checks, including powers and mixed indices.

ensure(b,msg)=if(!b,error(msg));
pell(u,n)={
  my(x=1,y=0,t);
  for(k=1,n,t=u*x+(u^2+1)*y; y=x+u*y; x=t);
  [x,y]
};
outside(u,n)={
  my(F=factor(pell(u,n)[2]),R=1);
  for(i=1,matsize(F)[1],
    my(q=F[i,1]);
    ensure(isprime(q),"composite base");
    if((u^2+1)%q && F[i,2]%2,R*=q)
  );
  R
};
layer(u,p,a)={
  my(P=p^a,N=u^2+1,M=pell(u,P/p),R=pell(u,P),T=pell(M[1],p));
  ensure(a>=1 && p%2 && isprime(p) && N%p==0,"layer input");
  ensure(M[1]^2+1==N*M[2]^2 && T[1]==R[1] && T[2]*M[2]==R[2],"composition");
  ensure(T[2]%p^2==p,"multiplicity at p");
  my(B=T[2]/p,C=outside(u,P)/outside(u,P/p));
  ensure(B%p==1 && denominator(C)==1 && issquarefree(C) && issquare(B/C),"kernel");
  ensure(gcd(B,N*M[2])==1 && C>=P^2,"size or old divisor");
  my(A=factor(B));
  for(i=1,matsize(A)[1],
    my(q=A[i,1]);
    ensure(q>P && q%4==1 && (q-kronecker(N,q))%P==0,"rank")
  );
  if(!isprime(C),return(0));
  ensure(C%P==1 && kronecker(N,C)==1,"singleton side");
  my(w=sqrt(Mod(N,C)),g=(u+w)/(u-w),s=kronecker(2,p));
  ensure(znorder(g)==P,"order");
  for(j=1,P-1,ensure(kronecker(lift(1+g^j),C)==s,"transfer"));
  ensure(C*(P+2)>=P^3+2*(P-1)^2,"energy");
  if(a>1,print("Sole witness at U=",u,", index ",P,", q=",C));
  if(s==kronecker(2,C),1,2)
};
block(u,h,d)={
  my(F=factor(d),L=1,M=pell(u,h),R=pell(u,h*d));
  for(i=1,matsize(F)[1],
    my(p=F[i,1],a=F[i,2]);
    ensure((u^2+1)%p==0,"support");
    L*=p^(a*(a+1))
  );
  my(c=outside(u,h*d)/outside(u,h));
  ensure(denominator(c)==1 && issquarefree(c) && c>=L && L>=d^2,"block size");
  ensure(gcd(c,M[1]^2+1)==1 && issquare(R[2]/(d*M[2]*c)),"block separation");
  print("U=",u,", h=",h,", d=",d,", lower bound ",L,", exact ratio ",c)
};
run()={
  my(counts=[0,0,0]);
  for(u=1,120,
    my(F=factor(u^2+1));
    for(i=1,matsize(F)[1],
      my(p=F[i,1],P=p,a=1);
      if(p==2,next);
      while((2*u+1)^P < 2^200,
        my(k=layer(u,p,a));
        counts[k+1]++; a++; P*=p
      )
    )
  );
  ensure(vecmin(counts)>0,"missing sign case");
  print("Multiple witnesses, matched and opposite singleton signs ",counts);
  block(2,5,5);
  block(3,3,5);
  block(8,1,65);
  block(8,13,5);
  block(8,5,13);
  block(2,1,125)
};
iferr(run(),E,print(E);quit(1));
