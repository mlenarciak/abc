\\ Exact divisions in one variable and on a real quadratic torus, Note 59.
cm(a)=[a,1;1,0];
gram(h)={my(m=matid(2)); for(i=1,#h,m=m*cm(h[i])); m*m~};
need(ok,msg)=if(!ok,error(msg));
{
  my(S=gram([x,1]),P=S[1,1],D=S[1,2],C=S[2,2],qr=divrem(C*D,P),R=qr[2]);
  need(P*C-D^2==1 && R==4*x+2,"polynomial remainder");
  need((C+D*R)%P==0,"second-order lift");
  need(D+P*R/2==2*(2*x+1)*(x^2+x+1),"trace polynomial");
  for(z=1,60,
    my(p=subst(P,x,z),d=subst(D,x,z),t=subst(R,x,z)/2);
    need((t*p+d)^2%p^2==p^2-1,"square-divisor specialization")
  );
  print("Polynomial half-word (z,1): remainder 4z+2, 60 exact specializations.");
}
{
  my(s=Mod(y,y^2-2),a=(x+1/x)/2,b=(x-1/x)/(2*s));
  my(S=gram([a,1,1,b]),P=S[1,1],D=S[1,2],C=S[2,2]);
  my(F=C*D/P,q=divrem(numerator(F),denominator(F))[1]);
  need(P*C-D^2==1 && q==x+2*s-1,"principal part on norm-one torus");
  my(A=1,B=0);
  for(i=1,32,
    [A,B]=[3*A+4*B,2*A+3*B];
    need(A^2-2*B^2==1,"Pell recurrence");
    my(M=gram([A,1,1,B]),p=M[1,1],d=M[1,2],c=M[2,2]);
    my(t=lift(Mod(c*d,p)/2),r=(c*d)%p);
    need((t*p+d)^2%p^2==p^2-1 && (2*t)%p==r,"Pell congruence");
    if(i>=4,need(4*p<5*r && 100*r<84*p,"fractional part bounds"));
  );
  print("Conic half-word (a,1,1,b): principal part z+2sqrt(2)-1; 32 integral tests.");
}
