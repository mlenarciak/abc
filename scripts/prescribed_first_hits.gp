\\ Prescribed valuations on a list of moving primes at the third sum mark.
pf_check(test,message) = if(!test,error(message));
pf_N(t) = t*(t^8-6*t^4-3);
pf_G(t) = 3*t^8+6*t^4-1;
pf_H(t) = pf_N(t)+pf_G(t);

\\ Lift a simple H-root to H(u)=0 mod q^e. The extra digit is left open.
pf_lift(root,q,e,derivative) = {
  my(u=root,m=q);
  for(j=2,e,
    my(delta=lift(-Mod(pf_H(u)/m,q)/subst(derivative,'x,u)));
    u+=m*delta; m*=q;
  );
  pf_check(pf_H(u)%m==0,"lift did not reach prescribed modulus");
  Mod(u,m)
};

pf_joint(primes,exponents,roots,derivative) = {
  my(k=#primes,A=prod(i=1,k,primes[i]^exponents[i]),R=vecprod(primes));
  my(residue=Mod(1,6), bound=ceil(2*(5/2)^k));
  for(i=1,k,residue=chinese(residue,pf_lift(roots[i],primes[i],exponents[i],derivative)));
  my(r0=lift(residue), r=r0, skips=0);
  while(1,
    my(ok=1);
    for(i=1,k,if(valuation(pf_H(r),primes[i])!=exponents[i],ok=0;break));
    if(ok,break);
    skips++; pf_check(skips<bound,"inclusion-exclusion bound"); r+=6*A;
  );
  pf_check(r>1 && r%6==1 && r<=6*A*bound,"height of selected seed");
  my(N=pf_N(r),G=pf_G(r),U=max(N,G)/8,V=min(N,G)/8);
  pf_check(U>V && gcd(N,G)==8 && gcd(U*V,6)==1,"reduced actual third slope");
  for(i=1,k,
    my(q=primes[i]);
    pf_check(valuation(U+V,q)==exponents[i] && gcd(r*(r^2-1)*(r^4+1)*U*V*(U-V),q)==1,
             "a prescribed first valuation is wrong");
  );
  pf_check(U<=r^9 && (U+V)%(A/R)==0,"height and controlled product of excesses");
  [skips,#Str(r),#Str(U)]
};

pf_run() = {
  my(H=pf_H('x), B=H/('x-1), derivative=deriv(H), primes=List(), roots=List());
  my(F='x^4+1,E=ellinit([0,0,0,F^2,0]),P=[F*'x^2,F^2*'x]);
  pf_check(ellmul(E,P,3)[1]/F==(pf_N('x)/pf_G('x))^2,"symbolic degree-nine tripling map");
  pf_check(B==('x^4+4*'x^3+4*'x^2+4*'x-3)*F+4 && polresultant(B,F)==256,
           "octic remainder and quartic resultant");
  forprime(q=5,1200,
    my(v=polrootsmod(B,q));
    if(#v,listput(primes,q);listput(roots,lift(v[1])));
  );
  my(nonzero=0,maxskip=0,total=0,big=[]);
  for(j=1,16,
    my(k=2*j,p=vector(k,i,primes[i]),u=vector(k,i,roots[i]));
    for(mode=1,2,
      my(e=vector(k,i,if(mode==1,2,1+(i+j)%5)));
      my(z=pf_joint(p,e,u,derivative));
      nonzero+=(z[1]>0);maxskip=max(maxskip,z[1]);total+=k;
      if(k==32 && mode==1,big=z);
    );
  );
  pf_check(nonzero>0,"all first CRT lifts happened to pass");
  print("32 lists, 2..32 distinct moving primes, ",total," prescribed first valuations. ",
        nonzero," lists needed a new CRT lift; maximum skipped = ",maxskip);
  print("32 simultaneous exact squares: seed digits = ",big[2],", third-pair height digits = ",big[3]);
};

pf_run();

\\ Four new odd-valuation primes on the same input quartic.
pf_four_marks() = {
  my(t='x,F=t^4+1,f=t^8-6*t^4-3,B=pf_H(t)/(t-1));
  my(polys=[f,t^8*subst(f,t,1/t),B,subst(B,t,-t)]);
  pf_check(f==(t^4-3)^2-12 && B==(F+2*t*(t^2+1))^2-12*t^4,"quadratic norm identities");
  pf_check(pf_N(t)==t*polys[1] && pf_G(t)==-polys[2] &&
           pf_H(t)==(t-1)*B && pf_N(t)-pf_G(t)==(t+1)*polys[4],"tripling octics");
  my(a=145,b=67,qs=[17592957279402119,4082582456101,2136188473,13221146623469053]);
  my(values=vector(4,j,b^8*subst(polys[j],t,a/b)));
  my(initial=a*b*(a-b)*(a+b)*(a^4+b^4));
  for(j=1,4,
    my(q=qs[j]);
    pf_check(poldegree(polys[j])==8 && polresultant(polys[j],deriv(polys[j]))!=0,"separable octic");
    pf_check(isprime(q) && initial%q!=0 && kronecker(3,q)==1,"new split prime");
    for(k=1,4,pf_check(valuation(values[k],q)==(j==k),"separate odd first valuations"));
  );
  print("four new split primes of valuation one at (145,67): ",qs);
};
pf_four_marks();

\\ Check a supplied increasing prime factorization and return its radical.
pf_certified_radical(n,f) = {
  my(previous=1, rad=1);
  for(j=1,matsize(f)[1],
    my(p=f[j,1],e=f[j,2]);
    pf_check(p>previous && isprime(p) && e>0,"invalid prime factor certificate");
    previous=p; rad*=p;
  );
  pf_check(factorback(f)==n,"certified factorization has wrong product");
  rad
};

pf_coupled_example() = {
  my(a=3676451,b=1782329,e=11,m=11^e,F=a^4+b^4,h=73);
  pf_check(2*b<a && a<3*b && gcd(a,b)==1 && gcd(a*b,6)==1,"seed conditions");
  pf_check(Mod(a,11)/b==2 && valuation(b^9*pf_H(a/b),11)==e && 47*m<a^2 && a^2<48*m,
           "root depth and seed height");
  my(kernel_factors=[2,1;73,2;337537,1;53588100794963017,1]);
  pf_certified_radical(F,kernel_factors);
  my(D=2*337537*53588100794963017);
  pf_check(F==D*h^2,"complete seed square part");
  my(N=b^9*pf_N(a/b),G=b^9*pf_G(a/b),r=max(N,G)/8,s=min(N,G)/8);
  my(E=ellinit([0,0,0,D^2,0]),P=[D*(a/b)^2,D^2*a*h/b^3],Q=ellmul(E,P,3));
  pf_check(ellisoncurve(E,P) && Q[1]/D==(N/G)^2 && gcd(N,G)==8 && gcd(r*s,6)==1
           && issquare((r^4+s^4)/D),"actual third row and squarefree kernel");
  my(marks=[r,s,(r-s)/2,(r+s)/2]);
  my(factors=[
    [5519,1;1782329,1;2516009069037387354173530036031918940806850684839,1],
    [23,1;37,1;47,1;53,1;59,1;71,1;977,1;2351,1;54673,1;4965666817,1;756541779193,1;2414274457362671,1],
    [2,1;5,1;191,1;1429,1;337751,1;14028121,1;223407419,1;2532810374415686019066358865593,1],
    [3,3;11,11;61,1;21839,1;105229,1;3419869,1;72474862391,1;65126968119955223,1]
  ]);
  my(J=1);
  for(i=1,4,
    for(j=i+1,4,pf_check(gcd(marks[i],marks[j])==1,"normalized marks overlap"));
    J*=pf_certified_radical(marks[i],factors[i]);
  );
  pf_check(vecprod(marks)==J*3^2*11^10,"exact repeat factors");
  pf_check((J^2*D)^51<r^406 && (J^2*D)^50>=r^398,"third-row weight thresholds");
  print("seed [3676451,1782329]: h1=73, v11((r3+s3)/2)=11, A0(3)/J3=3^2*11^10");
  print("r3=",r,", s3=",s,"; W3 below the 1/51 cutoff and at or above the 1/50 cutoff");
};

pf_coupled_example();

\\ Exact local reductions and depths on both census hits and several 11-adic digits.
pf_primitive_branch() = {
  my(samples=[[13,1,3],[145,67,2],[541,1,1],[5821,1,2],[55915,1,3],[3676451,1782329,11]]);
  my(indices=[1,5,7,11,13,121],checks=0);
  foreach(samples,row,
    my(a=row[1],b=row[2],e=row[3],F=a^4+b^4,D=core(F),h=sqrtint(F/D));
    my(E=ellinit([0,0,0,D^2,0]),P=[D*(a/b)^2,D^2*a*h/b^3]);
    my(F11=ellinit([0,0,0,Mod(D^2,11),0]),P11=Mod(1,11)*P);
    pf_check(ellisoncurve(E,P) && ellgroup(F11)==[12] && ellorder(F11,P11)==12 &&
             ellorder(F11,elladd(F11,P11,[0,0]))==12,"order twelve modulo 11");
    pf_check(valuation(ellmul(E,P,3)[1]/D-1,11)==e && valuation(pf_H(a/b),11)==e,
             "octic depth at the third multiple");
    my(S=ellmul(E,P,12));
    pf_check(valuation(S[1],11)==-2*e && valuation(S[2],11)==-3*e,"affine formal depths");
    my(Ep=ellinit([0,0,0,D^2+O(11^180),0]),Sp=[S[1]+O(11^180),S[2]+O(11^180)]);
    foreach(indices,m,
      my(U=ellmul(Ep,Sp,m),z=-U[1]/U[2],k=e+valuation(m,11));
      pf_check(padicprec(z,11)>k && valuation(z,11)==k,"scalar cost in the formal logarithm");
      checks++;
    );
    if(a==3676451,
      my(t=a/b,cof=[abs(b^8*(t^8-6*t^4-3))/8,abs(a^8*((1/t)^8-6*(1/t)^4-3))/8,
                      b^8*pf_H(t)/((t-1)*8*11^e),abs(b^8*pf_H(-t)/(-t-1))/8]);
      my(counts=vector(4));
      for(j=1,4,
        my(fac=factor(cof[j]));
        pf_check(pf_certified_radical(cof[j],fac)==cof[j],"stripped octic cofactor is squarefree");
        counts[j]=matsize(fac)[1];
      );
      pf_check(counts==[9,2,6,4] && valuation((a-b)/2,3)==2 && valuation(cof[3],3)==1,
               "squarefree cofactor counts and overlap at three");
    );
  );
  pf_check(2^668<44^123 && 44^6*16^26<5^150,"primitive-window cutoffs");
  print("primitive-window checks: ",#samples," order-twelve reductions, ",checks,
        " formal depths; depth-11 stripped octics have 9, 2, 6, 4 distinct prime factors");
};
pf_primitive_branch();

\\ Find all candidate half-abscissae by the doubling formula. Check each ordinate.
pf_is_local_double(D,P,q) = {
  if(#P==1 || denominator(P[1])%q==0,return(1));
  my(E=ellinit([D^2,0],q),target=Mod(1,q)*P);
  my(equation=('x^2-D^2)^2-4*target[1]*'x*('x^2+D^2));
  foreach(polrootsmod(equation,q),xx,
    foreach(ellordinate(E,xx),yy,if(ellmul(E,[xx,yy],2)==target,return(1)))
  );
  return(0);
};

pf_reduction_classes(D,E,U,V,T) = {
  my(P=elladd(E,U,V),qs=[5,5009,120193]);
  pf_check(issquare(P[1]/2) && vecmin(apply(isprime,qs)) &&
           qs[2]%(8*D)==1 && qs[3]%(8*D)==1,"local Kummer controls");
  pf_check(apply(q->pf_is_local_double(D,P,q),qs)==[0,0,1],"opposite halving in the same residue class");
  my(classes=vector(8,j,elladd(E,elladd(E,ellmul(E,U,bittest(j-1,0)),
                                         ellmul(E,V,bittest(j-1,1))),ellmul(E,T,bittest(j-1,2)))));
  my(indices=vector(8,j,j-1));
  my(kernels=apply(q->select(j->pf_is_local_double(D,classes[j+1],q),indices),[17,41]));
  my(r=ellrank(E));
  pf_check(kernels==[[0,7],[0,3]] && r[1]==2 && r[2]==2 && elltors(E)[1]==2,
           "injective joint reduction on the three-dimensional group modulo two");
  print("E_626: U+V locally doubles at 120193, fails at 5 and 5009; kernels at 17 and 41 ",kernels);
};

\\ Three off-window pairs on E_626 test the two torsion possibilities for
\\ a rational half of the difference and the two orders for a half of the sum.
pf_rank_two_halves() = {
  my(D=626,E=ellinit([D^2,0]),T=[0,0],U=[626/25,391876/125],
     V=[17214078528/43256929,4209917778246960/284500822033]);
  pf_check(ellisoncurve(E,U) && ellisoncurve(E,V) && core(D)==D && isprime(313)
           && issquare(U[1]/D) && issquare(V[1]/313),"independent abscissa squareclasses");
  pf_reduction_classes(D,E,U,V,T);
  my(P=elladd(E,elladd(E,U,ellmul(E,V,4)),T),t);
  pf_check(issquare(P[1]/D,&t) && 2<t && t<3 && Mod(t,11)==2
           && #digits(numerator(t))==63 && valuation(pf_H(t),11)==1
           && Mod(P[2],11)==8,"first depth-one row on E_626");
  my(halves=[[-4,1],[13,5],[17,4]],digitsR=[61,481,680]);
  for(i=1,#halves,
    my(Q=elladd(E,ellmul(E,U,halves[i][1]),ellmul(E,V,halves[i][2])));
    my(R=ellsub(E,P,ellmul(E,Q,2)));
    if(i>1,R=elladd(E,R,T));
    pf_check(issquare(R[1]/D,&t) && 2<t && t<3 && Mod(t,11)==2 && Mod(R[2],11)==8
             && #digits(numerator(t))==digitsR[i] && valuation(pf_H(t),11)==1,
             "second depth-one row with coherent reduction");
    if(i==1,
      my(diff=ellsub(E,P,R),triple=elladd(E,ellmul(E,P,2),R));
      pf_check(R==elladd(E,elladd(E,ellmul(E,U,9),ellmul(E,V,2)),T)
               && abs(matdet([1,4;9,2]))==34 && valuation(Q[1]/D,11)==2
               && valuation(diff[1]/D,11)==-2 && valuation(triple[1]/D-1,11)==1,
               "index multiple of 34 and rational two-torsion lift of the half");
    ,
      my(W=ellsub(E,P,Q),v=valuation(ellmul(E,W,3)[1]/D,11));
      my(Z=if(v>0,elladd(E,W,T),W),z=Z[1]/D);
      pf_check(ellmul(E,W,2)==elladd(E,elladd(E,P,R),T) && valuation(Q[1]/D-1,11)==1
               && v==if(i==2,-2,2) && valuation(3*z^4+6*z^2-1,11)==1,
               "orders three and six for the half of the sum");
    );
  );
  print("E_626: three off-window pairs, determinant 34 and both division-polynomial lifts verified");
};
pf_rank_two_halves();

\\ Five inputs on the same 11-adic branch for which 17 divides the input square factor.
pf_recurrent_17() = {
  my(rows=[
    [2,145,67],
    [43,116209836043927726751921,40437106419778668302123],
    [72,61483190872319468331670322657489592659,24117513998644437550955416241177285315],
    [120,1731069138774083472429618110560033072860318220476192064844565499,778222259958694117684183431044820378816857747328156790766124653],
    [159,82266590307937867129009310268895154973272517708307549281767933448699321597392194843,40370687702878111956137234271429458919136152676746477385482056434290957753240731195]
  ],labels=vector(5),matches=0);
  for(i=1,#rows,
    my(e=rows[i][1],a=rows[i][2],b=rows[i][3],t=a/b);
    pf_check(2*b<a && a<3*b && gcd(a,b)==1 && gcd(a*b,66)==1 && a^2<=256*11^e
             && Mod(t,11)==2 && valuation(pf_H(t),11)==e,"saturated 11-adic row");
    pf_check(valuation(a^4+b^4,17)\2==1,"input square factor at 17");
    labels[i]=lift(Mod(t,17));
    for(j=1,i-1,
      my(prev=rows[j],det=abs(a*prev[3]-b*prev[2]),g=if(labels[i]==labels[j],17,1));
      matches+=(g==17);
      pf_check(det%(2*11^min(e,prev[1])*g^2)==0 && 6*det<a*prev[2]
               && 12*g^2*prev[2]<256*a,"paired height gap");
      if(i==2 && j==1,
        my(cofactor=det/(11^2*17^2));
        pf_check(cofactor==54982372503510274488 && gcd(cofactor,11*17)==1
                 && Mod(t,17^2)==110 && Mod(prev[2]/prev[3],17^2)==110,
                 "matched roots and exact determinant");
      );
    );
  );
  pf_check(labels==[8,8,2,8,9] && matches==3,"four possible root labels");
  print("five square-factor hits at 17: root labels ",labels,", matched pairs ",matches);
};

pf_recurrent_17();

pf_two_places() = {
  my(samples=[
    [27941,13877,17,2,78,[2,41,89,5209,203641]],
    [160987,60523,41,3,76,[2,121223817461041]]
  ]);
  foreach(samples,row,
    my(a=row[1],b=row[2],p=row[3],root=row[4],cof=row[6]);
    pf_check(gcd(a,b)==1 && gcd(a*b,66*p)==1 && 2*b<a && a<3*b
             && Mod(a/b,11)==2 && Mod(a/b,p)==root,"two-place seed");
    pf_check(valuation(pf_H(a/b),11)==2 && valuation(a^4+b^4,p)==4
             && a^2<row[5]*11^2*p^4,"two-place exact depths and height");
    pf_check(isprime(p) && #Set(cof)==#cof && !setsearch(Set(cof),p)
             && vecmin(apply(isprime,cof)) && a^4+b^4==p^4*vecprod(cof),
             "certified complete quartic square part");
  );
  print("two-place seeds [27941,13877], [160987,60523]: exact depth 2 at 11, square parts 17^2 and 41^2");
};

pf_two_places();

\\ Enumerate the complete balanced box with its exact 11-adic depth. The inverse
\\ of the two-column basis gives finite coefficient bounds before any factoring.
pf_depth32_census() = {
  my(m=11,u=2,hits=List(),rows=0,certificates=0,maxdigits=0);
  for(e=1,32,
    my(nextu=u+m*lift(-Mod(pf_H(u)/m,11)/3),nextm=11*m);
    pf_check(pf_H(nextu)%nextm==0,"next 11-adic digit");
    my(basis=[m,u;0,1]); basis=basis*qflll(basis);
    pf_check(abs(matdet(basis))==m,"changed lattice index");
    my(cap=sqrtint(256*m),s=basis[,1],t=basis[,2]);
    my(imax=cap*(2*abs(t[2])+abs(t[1]))\(2*m),jmax=cap*(2*abs(s[2])+abs(s[1]))\(2*m));
    for(i=-imax,imax,for(j=-jmax,jmax,
      my(point=i*s+j*t,a=point[1],b=point[2]);
      if(!(0<2*b && 2*b<a && a<3*b && a<=cap && m<=256*a^2),next);
      if(gcd(a,b)!=1 || gcd(a*b,66)!=1 || (a-nextu*b)%nextm==0,next);
      pf_check((a-u*b)%m==0,"wrong residue in exact-depth lattice");
      my(F=a^4+b^4,f=factor(F),h=1);
      pf_check(factorback(f)==F,"reconstruction of quartic");
      for(k=1,matsize(f)[1],
        pf_check(isprime(f[k,1]),"uncertified quartic prime");
        certificates++; h*=f[k,1]^(f[k,2]\2);
      );
      rows++; maxdigits=max(maxdigits,#Str(F));
      if(h>1,listput(hits,[e,a,b,h]));
    ));
    m=nextm;u=nextu;
  );
  pf_check(rows==60 && maxdigits==72 && certificates==254
           && Vec(hits)==[[2,145,67,17],[11,3676451,1782329,73]],"depth-32 census");
  print("balanced depths 1..32: ",rows," fully factored quartics, up to ",maxdigits,
        " digits; ",certificates," prime-factor checks; nontrivial square parts ",Vec(hits));
};

pf_depth32_census();
