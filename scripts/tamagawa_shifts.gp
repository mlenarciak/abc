\\ Exact local and ordinary 2-cover checks for the common shifts in Note 36.
benchmark_curve(b,m) = {
  my(z=13*29^b, d=core(z^2+1)/2, Y=sqrtint((z^2+1)/(2*d)));
  return(ellinit([0,4*Y*d^2*m,0,2*d^3*z^2*m^2,0]));
};

check_quaternion(b,minus,plus,discplus,expected) = {
  my(A=benchmark_curve(b,minus), B=benchmark_curve(b,plus), disc=minus*discplus);
  my(P=Vec(factor(2*ellglobalred(A)[1]*ellglobalred(B)[1]*abs(disc))[,1]));
  my(finite=select(p->ellrootno(A,p)*ellrootno(B,p)*hilbert(-1,disc,p)==-1,P));
  if(finite!=[expected] || #ell2cover(A)!=1 || #ell2cover(B)!=1, error("quaternion or seed Selmer"));
  if(ellrootno(A)!=1 || ellrootno(B)!=1 || hilbert(-1,disc,0)!=-1, error("global or real sign"));
  print("b=",b,", discriminants ",[minus,discplus],", finite quaternion discriminant ",expected);
};

check_shift(seeds,u,P,types) = {
  my(d=71065);
  if(!issquarefree(u) || P!=Vec(factor(u)[,1]) || #types!=#P || u%8!=1, error("shift parameters"));
  foreach(seeds,m,
    my(A=benchmark_curve(1,m), E=benchmark_curve(1,m*u), bad=Vec(factor(ellglobalred(A)[1])[,1]));
    if(vecmin(apply(p->kronecker(u,p),bad))!=1, error("common shift at bad primes"));
    for(i=1,#P,
      my(q=P[i], red=elllocalred(E,q), split=kronecker(2*d,q));
      if(elllocalred(A,q)[1]!=0 || red[1]!=2 || red[2]!=-1 || red[4]!=types[i] || red[4]!=3+split,
        error(Str("new local fiber at ",q)));
    );
    if(#ell2cover(E)!=1, error(Str("ordinary 2-Selmer dimension at ",[m,u])));
  );
  print("u=",u,", new Tamagawa factors ",types,", Selmer dimension one for ",seeds);
};

check_layers() = {
  foreach([2,4,8], k,
    my(m=2*k-1);
    for(j=0,k-1,if(binomial(m-j,k-j)%2 != (j==0),error("fixed layer parity")));
    for(D=0,k-1,if(4^D*binomial(m-2*D,k-D)<binomial(m,k),error("slice support fraction")));
  );
  my(k=4,m=7,polys=[[[1,2],[4]],[[1,4,16],[2,8],[32]],[[3,12],[48],[5,18,96]]]);
  foreach(polys,terms,
    my(D=vecmax(vector(#terms,i,#terms[i])), ones=0);
    for(x=0,2^m-1,if(hammingweight(x)==k,
      my(value=1);
      foreach(terms,monomial,
        value+=prod(i=1,#monomial,hammingweight(bitand(x,monomial[i]))%2)
      );
      ones+=value%2
    ));
    if(ones%2!=1 || ones<binomial(m-2*D,k-D),error("Boolean layer support"));
  );
  print("Boolean layer parity and support checked at weights 2, 4 and 8");
};

run_checks() = {
  check_layers();
  check_quaternion(1,-47,401,401,29);
  check_quaternion(1,-47,206,824,2);
  check_quaternion(2,-11,17,17,13);
  check_quaternion(2,-11,149,149,29);
  if(elllocalred(benchmark_curve(1,1),2)[1]!=8, error("dyadic conductor exponent"));

  my(seeds=[-47,206,401], split=[2609,49409], inert=[157793,341273]);
  foreach(split,q,
    my(root=lift(sqrt(Mod(2*71065,q))));
    foreach(seeds,m,
      if(kronecker(lift(Mod(71065*m*(root-2*71065),q)),q)!=-1, error("quartic preserving sign"));
    );
    check_shift(seeds,q,[q],[4]);
  );
  if(kronecker(split[1],split[2])!=1, error("mutual split-prime symbol"));
  check_shift(seeds,split[1]*split[2],split,[4,4]);
  check_shift([-47,206],1193*5417,[1193,5417],[2,2]);
  check_shift(seeds,inert[1]*inert[2],inert,[2,2]);
  check_shift(seeds,split[1]*inert[1]*inert[2],concat([split[1]],inert),[4,2,2]);
  print("PASS");
};

iferr(run_checks(),err,print("FAIL ",err);quit(1));
