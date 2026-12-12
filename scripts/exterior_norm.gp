\\ Independent ordinary class-order certificates by indefinite forms.
\\ Run with gp -q -f exterior_norm.gp.  See Note 97.
principal(m,F)=
{
   my(I=qfbred(Qfb(1,0,-m)),J=I,A=qfbred(F));
   for(j=0,200,
      if(A==J,return(1));
      J=qfbred(J,1);
      if(J==I,return(0));
   );
   error("principal period overrun");
}
oriented(m,g,q)=
{
   my(c=lift(1/Mod(g,q)));
   return(Qfb(q,2*c,(c^2-m)/q));
}
verifyOrder(m,P,h)=
{
   if(!principal(m,qfbpow(P,h)),error(["no return",m,h]));
   my(V=factor(h)[,1]);
   for(i=1,#V,if(principal(m,qfbpow(P,h/V[i])),error(["proper return",m,h,V[i]])));
}
row(n,g,h,k,t)=
{
   my(U=13*29^n,m=(U^2+1)/g^2,A=oriented(m,g,29),B=oriented(m,g,13),C=Qfb(2,0,-m/2));
   verifyOrder(m,A,h); verifyOrder(m,B,k); verifyOrder(m,C,2);
   if(!principal(m,qfbcomp(qfbcomp(qfbpow(A,n),B),C)),error("relation"));
   my(T=principal(m,qfbcomp(qfbpow(A,h/2),C)));
   if(T!=t,error("P2 membership"));
   print([n,g,h,k,h*(2-T),T]);
}
row(1,1,4,4,0)
row(2,1,218,218,0)
row(3,1,2288,2288,0)
row(3,5,2288,2288,0)
row(3,25,1144,1144,1)
row(4,1,361712,90428,0)
