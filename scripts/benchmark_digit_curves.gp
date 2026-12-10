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

\\ Two marked digits at arbitrary positions, Note 61.
wordmat(word)={my(m=matid(2)); for(j=1,#word,m=m*cm(word[j])); m};
two_positions(A,B,R,a,b,symbolic)={
  my(i=A[1,1],k=A[2,1],sg=matdet(A),g=B[1,1],e=matdet(B),RR=R*R~);
  my(h=RR[1,1],s=b*g+B[1,2],n=i*(a*g+B[2,1])+A[1,2]*g);
  my(c=h*s+RR[1,2]*g,d=e*i*h,S=c^2+g^2,W=A*cm(a)*B*cm(b)*R);
  my(F=W*W~,p=F[1,1],dd=F[1,2],cc=F[2,2],L=g^2*h*p);
  my(V=[s,g]*R,c0=V*V~,d0=W[1,]*V~,t,u,v0,J);
  need(h*c0==S && g*h*d0==n*S+d*c && L==n^2*S+2*d*n*c+d^2,"two-digit frame");
  need(i^3*cc*dd==p*(k^3*p+3*k^2*sg*d0+3*k*c0)+sg*c0*d0-2*k*i^2,"prefix");
  if(symbolic,t=(cc*dd-3*p)/2,
    if(p%2==0,return(0)); t=lift(Mod(cc*dd,p)/2); if(t==0,t=p)
  );
  u=sg*(2*i^3*t+2*k*i^2);
  v0=(c0*d0-u)/p; J=g*S-h*n*v0;
  if(!symbolic,need(type(v0)=="t_INT" && (t*p+dd)^2%p^2==p^2-1,"integral row"));
  need(L*J==g^2*h^2*n*u+g*d*S*(n*c+d),"first integer");
  need(L*(n*J-g*d*c)==g^2*h^2*n^2*u+g*d^2*(n*(g^2-c^2)-d*c),"second integer");
  need(L*(n*(n*J-g*d*c)+g*d^2)==g^2*h^2*n^3*u+g*d^2*(2*n^2*g^2+d*n*c+d^2),"third integer");
  return(1);
};
{
  my(blocks=[[],[1],[1,2],[3,2,1]],symbolic=0,integral=0);
  foreach(blocks,aa,foreach(blocks,bb,foreach(blocks,rr,
    my(A=wordmat(aa),B=wordmat(bb),R=wordmat(rr));
    symbolic+=two_positions(A,B,R,x,z,1);
    for(a=1,6,for(b=1,7,integral+=two_positions(A,B,R,a,b,0)))
  )));
  need(symbolic==64 && integral>1000,"two-digit controls");
  forstep(a=2,120,2,
    my(S=gram([a,a]),t=a/2,p=S[1,1],U=t*p+S[1,2]);
    need(p==a^4+3*a^2+1 && 2*U==a*(a^4+5*a^2+5),"fifth-power control");
    need(U^2+1==(t^2+1)*p^2,"fifth power of period-one unit")
  );
  foreach([2,13,29],q,for(j=0,q-1,need((j^4+5*j^2+5)%q,"trace prime root")));
  print(symbolic," symbolic frames, ",integral," integral frames, 60 fifth powers and all three trace primes.");
}

{
  my(S=gram([2,2*x^3,2*x,2*x^2]),p=S[1,1],d=S[1,2],c=S[2,2],t=x^4+(x-1)/4);
  need(2*t*d+c==p*x^4 && p*c-d^2==1,"three large digits");
  my(f=169,m=subst(t^2+x^4,x,f),u=subst(t*p+d,x,f),P=subst(p,x,f));
  need(P==138957026132185269823611206233 && isprime(P),"prime control");
  need(m==665416678520292890 && issquarefree(m) && u^2+1==m*P^2,"cofactor control");
  need(P^4>32*u^3 && u%13==4 && u%29==27,"trace and size");
  my(unit=quadunit(quaddisc(m)));
  need(norm(unit)==-1 && trace(unit)==2*u,"maximal-order fundamental unit");
  print("Period nine with three growing digits: prime denominator, squarefree cofactor and fundamental unit at r=42.");
}

{
  my(f=1+x*z,S=gram([x,x*f^3,x*f,x*f^2]),p=S[1,1],d=S[1,2],c=S[2,2]);
  my(u2=(x*f^4+z)*p+2*d);
  need((x*f^4+z)*d+c==p*f^4,"general period-nine identity");
  my(m4=(x*f^4+z)^2+4*f^4,p2=subst(p,z,2),m2=subst(m4,z,2));
  need(poldegree(p,x)==20 && poldegree(m4,x)==10 &&
       poldegree(p2,x)==20 && poldegree(m2,x)==10 &&
       polresultant(p2,m2,x)%3==1,"coprime cofactor specialization");
  need(subst(p,x,0)==1 && subst(u2,x,0)==z,"all local moduli");
  need(vector(3,j,subst(subst(u2,x,2),z,j-1)%3)==[2,0,2],"removed class at 3");
  foreach([2,3,7,13,29,101,2^7*13^2*29^3],m,
    my(a=2*m,r=26*29^227%m); if(r%2,r+=m); if(r==0,r=2*m);
    need(r>0 && r%2==0 && subst(subst(p,x,a),z,r)%m==1%m,"local parameters");
    need(subst(subst(u2,x,a),z,r)%m==26*29^227%m,"exact local target");
  );
  print("A=2 modulo 3 is impossible; the full two-parameter family specializes to P=1, 2U=R at A=0.");
}

{
  my(n=1898799368959,per=2274766782289,qs=[101,109,137],a=2262*n,r=754,f=1+a*r);
  my(t=(a*f^4+r)/2,m=t^2+f^4,S=gram([a,a*f^3,a*f,a*f^2]),p=S[1,1],u=t*p+S[1,2]);
  need(per==prod(i=1,#qs,qs[i]^2) && vector(3,i,valuation(m,qs[i]))==[1,1,1],"moving cofactor primes");
  need(vector(3,i,p%qs[i])==[80,101,125],"cofactor primes outside denominator");
  need(2*u%1131==26*29^227%1131 && p%1131==1 && m*p^2==u^2+1,"joint near miss");
  print("One class modulo 2274766782289 has exact cofactor valuations 1 at 101, 109, 137 and the exact trace residue modulo 1131.");
}

\\ Square approximation to the sparse trace, Note 62.
digitapprox(a,f)=8*a^4*f^8+4*a^2*f^4*(5*f+4)+15*f^2+4*f+8;
digitrem(a,f)=8*a^4*f^6*(5*f-8)+a^2*f^2*(95*f^2-56*f-192)+64*(f-1);
{
  my(f=1+x*z,S=gram([x,x*f^3,x*f,x*f^2]),T=(x*f^4+z)*S[1,1]+2*S[1,2],B=digitapprox(x,f));
  need(64*x*T-(x*B)^2==digitrem(x,f),"exact square remainder");
  my(low=subst(subst(T,x,x*y),z,z*y));
  need(polcoef(low,0,y)==0 && polcoef(low,1,y)==z+9*x && polcoef(low,2,y)==0,"cubic congruence at the origin");
  need(polcoef(low,3,y)==30*x^3+26*x^2*z && polcoef(low,4,y)==0,"fifth-order congruence");
  my(roots=0);
  for(a=0,28,for(r=0,28,if(subst(subst(T,x,a),z,r)%29==0,
    roots++; need(digitapprox(a,1+a*r)%29!=0,"primitive approximant at 29"))));
  need(roots==29,"exact mod-29 zero count");
  my(tests=0);
  for(a=2,41,for(r=2,41,
    my(F=1+a*r,tval=subst(subst(T,x,a),z,r),v=digitapprox(a,F),E=digitrem(a,F));
    need(E>0 && E<40*a^4*F^7,"square remainder size");
    need(sqrtint(64*a*tval)==a*v,"consecutive integer squares");
    need(a^9*F^16<=tval && tval<=100*a^9*F^16,"two-sided trace height");
    tests++));
  my(adj=select(j->8*(128+1)<=113+128*j && 266*128>3*(113+128*j)+41,vector(101,i,i-1)));
  need(adj==vector(80,i,i+7) && 754*10^16<29^13 && 214^48*754^3<29^83,"explicit recurrence window");
  need(214^25*10^48<=214^48 && 10^75<=214^48,"common 29-power constants");
  print("Square completion: ",tests," integer square gaps; 29 trace zeros among 841 residue pairs, all with unit approximant. Adjacent benchmark indices j=8 through 87 must have distinct first-digit squareclasses.");
}

{
  my(S=gram([2,4,2,2]),p=S[1,1],t=324187398,u=t*p+S[1,2],m=105097469313211937);
  my(unit=quadunit(quaddisc(m)));
  need(p==2801 && isprime(p) && u==952916^2 && u^2+1==m*p^2,"alternative half-word");
  need(issquarefree(m) && norm(unit)==-1 && trace(unit)==2*u && 13^3*p^4<u^3,"scope of square gap");
  print("The alternative half-word (2,4,2,2) has prime denominator 2801 and square first digit times trace; it misses the size cutoff.");
}

\\ Integer square roots give the 13 base-29 digits following each k=113+128j.
{
  my(last=255,limit=10000,window=29^13,step=29^128);
  my(top=64*754*29^(2*(113+128*last+13)),count=0,least=window,where=[]);
  for(d=1,limit,if(d!=754 && issquarefree(d),
    my(block=digits(sqrtint(top\d),step));
    need(#block==last+1,"aligned base-29 blocks");
    for(i=1,#block,
      my(w=block[i]%window);
      if(w<least,least=w; where=[d,i-1]);
      count++)));
  need(least>0 && #where==2,"finite squareclass sieve");
  my(d=where[1],j=where[2],direct=64*754*29^(2*(113+128*j+13)));
  need(sqrtint(direct\d)%window==least,"direct control of minimum digit block");
  print("Squarefree d <= ",limit,", j=0..",last,": ",count," irrational-target pairs, minimum 13-digit block ",least," at [d,j]=",where,". The rational class 754 is excluded by the square gap.");
}

\\ Cubic approximation, shifted norm and local trace parameter, Note 63.
{
  my(a=x,r=z,f=1+a*r,S=gram([a,a*f^3,a*f,a*f^2]),p=S[1,1],T=(a*f^4+r)*p+2*S[1,2]);
  my(C=a*f*(3*a^2*f^4+5*f+4));
  my(E=9*a^6*f^8*(f-1)*(5*f-2)+a^4*f^4*(145*f^3-57*f^2-51*f+44)+27*a^2*(5*f^4+f^3+f^2+f+1)+27*(f-1));
  need(a*(27*T-f*C^3)==E,"cube remainder for the matrix trace");
  my(Q=a^8*y^12*(y-1)+a^6*y^8*(5*y^2-y-4)+a^4*y^4*(10*y^3+y^2-5*y-6)+a^2*(10*y^4-y^3-2*y^2-3*y-4)+5*y-4);
  need(r*T-r^2+1==f^4*subst(Q,y,f) && subst(Q,y,0)==-4*(a^2+1),"shifted norm and its leading residue");
  my(ctrl=subst(subst(T,x,6),z,12),pc=subst(subst(p,x,6),z,12),fc=73);
  my(tc=(6*fc^4+12)/2,mc=tc^2+fc^4);
  need(isprime(pc) && valuation(12*ctrl-12^2+1,fc)==4 && kronecker(mc,fc)==1,"shifted valuation and splitting on a prime-denominator row");
  my(dx=deriv(T,x),dz=deriv(T,z));
  foreach([13,29],q,
    my(n=0,bad=0);
    for(i=0,q-1,for(j=0,q-1,
      if(subst(subst(T,x,i),z,j)%q==0,
        n++; if(subst(subst(dx,x,i),z,j)%q==0 && subst(subst(dz,x,i),z,j)%q==0,bad++))));
    need(n==q && bad==0,"all trace zeros are smooth"));
  my(tests=0);
  forstep(i=2,60,2,forstep(j=2,60,2,
    my(F=1+i*j,V=subst(subst(T,x,i),z,j),c=i*F*(3*i^2*F^4+5*F+4));
    need((F*c)^3<27*F^2*V && 27*F^2*V<(F*c+1)^3,"consecutive integer cubes");
    tests++));
  print("Cubic and shifted-norm polynomial identities; ",tests," consecutive-cube checks. All 13 and 29 trace zeros are smooth modulo their respective primes.");
}

{
  my(s=x,L=1+6*s^2+s^4,M=1+10*s^2+5*s^4,N=9+84*s^2+126*s^4+36*s^6+s^8);
  my(a=s*M^3/L^4,r=-s*N*L^4/M^5,f=1+a*r,S=gram([a,a*f^3,a*f,a*f^2]),p=S[1,1]);
  need(f==(1-s^2)*L^2/M^2 && p==M^4/L^5 && a^2*f^4+f+1==2*L/M,"local parameter and inverse");
  need((a*f^4+r)*p+2*S[1,2]==0 && 2*a==s*p*(a^2*f^4+f+1),"rational zero trace");
  foreach([13,29],q,for(i=0,q-1,need(subst(L*M,x,i)%q,"parameter denominators")));
  print("Rational zero-trace parameter and inverse verified identically; all parameter denominators are units at 13 and 29.");
}

tracequartic(k,a,t)=k^4+6*k^2*a^2+4*t*k*a^3+(t^2+1)*a^4;
tracequintic(k,a,t)=k^5+10*k^3*a^2+10*t*k^2*a^3+5*(t^2+1)*k*a^4+(t^3+2*t)*a^5;
{
  my(a=x,r=y,f=1+a*r,S=gram([a,a*f^3,a*f,a*f^2]),p=S[1,1],d=S[1,2],t=(a*f^4+r)*p+2*d,k=p-a*d);
  need(tracequartic(k,a,t)==p^3 && tracequintic(k,a,t)==p^4 && k^2+t*k*a-a^2==f*p^2,"binary forms on the positive trace chart");
  my(u=1+a^2*f^3,xx=u^2+a^2*f^2,yy=a*(f*u+1));
  need(k^2+a^2==p*xx && 2*k*a+t*a^2==p*yy,"exact Gaussian content of the quartic");
}
{
  my(b=tracequartic(x,1,y),c=tracequintic(x,1,y),z=x^2+x*y-1,a=c^3/b^4,f=z*b^2/c^2,r=(f-1)/a);
  my(S=gram([a,a*f^3,a*f,a*f^2]),p=S[1,1],d=S[1,2]);
  need((a*f^4+r)*p+2*d==y && p==c^4/b^5 && (p-a*d)/a==x,"rational inverse at arbitrary trace");
  need(polresultant(b,c,x)==(y^2+4)^6,"quartic-quintic resultant");
  print("For every trace the rational chart and its inverse agree; binary quartic and quintic equal P^3 and P^4. Resultant (T^2+4)^6.");
}
{
  my(s=4+x,f=1+s,a=2);
  my(v=a^10*f^16+a^8*f^12*(5*f+4)+a^6*f^8*(10*f^2+11*f+6)+a^4*f^4*(10*f^3+9*f^2+7*f+4)+a^2*(5*f^4+f^3+f^2+f+1)+f-1);
  my(hi=2^10*(25*s+16)^25-25^25*s^9*v,lo=25^25*s^34*(1+s)^16-(25*s^2+16*s-25)^25);
  need(poldegree(hi)==23 && poldegree(lo)==48 && vecmin(Vec(hi))>0 && vecmin(Vec(lo))>0,"signed 25th-root error certificates");
  print("The 25th-root upper and lower gaps have 24 and 49 strictly positive coefficients after s=4+x.");
}

\\ Signed height window used to determine the integral points at trace 483.
{
  my(u=2+x,v=2+y,f=1-u*v,S=gram([u,u*f^3,u*f,u*f^2]));
  my(t=(u*f^4-v)*S[1,1]+2*S[1,2],top=u^25*v^16);
  my(gaps=[t-top+16*u^24*v^15,top-t],stats=List());
  foreach(gaps,g,
    my(coeffs=List());
    for(i=0,poldegree(g,x),my(c=polcoef(g,i,x));if(c,
      for(j=0,poldegree(c,y),my(z=polcoef(c,j,y));if(z,listput(coeffs,z)))));
    listput(stats,[#coeffs,vecmin(Vec(coeffs))]));
  need(Vec(stats)==[[360,120],[400,16]],"signed trace coefficient certificates");
  my(diag=subst(subst(t,x,z-2),y,z-2)-z^41+16*z^39);
  need(poldegree(diag,z)==37 && polcoef(diag,37,z)==120,"sharp diagonal coefficient");
  print("The opposite-sign trace bounds have 360 and 400 nonzero coefficients with minima 120 and 16. The diagonal remainder has degree 37 and leading coefficient 120.");
}
