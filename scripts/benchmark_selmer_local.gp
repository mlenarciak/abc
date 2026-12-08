\\ Run with gp -fq benchmark_selmer_local.gp (PARI/GP, no packages).
\\ For odd p, class bits are (v_p(x) mod 2, nonsquare-unit bit).
\\ The two places with special Kummer convention are O -> 1 and (0,0) -> B.

classbits(q,p) = {
  my(v=valuation(q,p), unit=lift(Mod(q/p^v,p)));
  return(2*(v%2) + (kronecker(unit,p)<0));
};

square_or_zero(q,p) = if(q==0,1,classbits(q,p)==0);

check_local(A,B,d,m,p,moving,full) = {
  my(t=valuation(m,p), av=valuation(A,p), bv=valuation(B,p));
  my(expected, disc=A^2-4*B, count=0, seen=0, seenpts=0);
  if(moving,
    \\ For v <= 1+t, x^2 is the unique least term inside x^2+Ax+B.
    \\ For v >= 2+t, B is the unique least term. This covers all integer v.
    if(bv!=3+2*t || av<2+t, error("moving valuation certificate failed"));
    if(classbits(B,p)!=classbits(2*d,p), error("wrong torsion class"));
    expected=1+2^classbits(2*d,p),
    \\ Inert twist prime: v<1 gives the x^2 regime, v>1 the B regime.
    \\ At v=1 the residual quadratic has nonsquare discriminant, so the
    \\ cubic has odd valuation 3 for EVERY p-adic unit lift.
    if(t!=1 || bv!=2 || av<1 || classbits(B,p)!=1, error("bad inert input"));
    if(valuation(disc,p)!=2 || classbits(disc,p)!=1,
       error("inert residual quadratic has wrong discriminant"));
    expected=3
  );
  my(torsion=classbits(B,p), nonres=2);
  seen=bitor(1,2^torsion);
  while(kronecker(nonres,p)!=-1,nonres++);
  for(v=-2,6,
    for(i=1,if(full,p-1,2),
      my(a=if(full,i,if(i==1,1,nonres)), x=p^v*a);
      my(f=x*(x*x+A*x+B), c=classbits(x,p));
      count++;
      if(square_or_zero(f,p), seenpts=bitor(seenpts,2^c))
    )
  );
  seen=bitor(seen,seenpts);
  if(seen!=expected || seenpts!=expected,
     error(Str("p=",p," m=",m," observed masks ",[seen,seenpts]," expected ",expected)));
  return(count);
};

run() = {
  my(nrows=0,nmoving=0,ninert=0,noverlap=0,nfull=0,nlarge=0,nxs=0);
  forstep(b=1,3,2,
    my(x=29^b,z=(13*x)^2,D=core(z+1),d=D/2,Y=sqrtint((z+1)/D));
    my(moving=Vec(factor(d)[,1]), tails=List([1,33]));
    my(overlaps=Set(concat([1,d],moving)), rows_here=0);
    if(z+1!=2*d*Y^2 || !issquarefree(d),error("benchmark input failed"));
    forprime(q=3,31,
      if(gcd(q,754*d)==1 && kronecker(2*d,q)==-1,listput(tails,q)));
    my(tailvec=Set(Vec(tails)));
    for(i=1,#overlaps, for(j=1,#tailvec, forstep(signm=-1,1,2,
      my(m=signm*overlaps[i]*tailvec[j],A=4*Y*d^2*m,B=2*d^3*z*m^2);
      my(Adual=-2*A,Bdual=8*d^3*m^2, newpr=Vec(factor(tailvec[j])[,1]));
      if(!issquarefree(abs(m)) || A^2-4*B!=Bdual || Adual^2-4*Bdual!=16*B,
         error("twist pair or discriminant failed"));
      nrows++; rows_here++;
      for(curve=1,2,
        my(aa=if(curve==1,A,Adual),bb=if(curve==1,B,Bdual));
        for(k=1,#moving,
          my(p=moving[k],full=p<=257);
          nxs+=check_local(aa,bb,d,m,p,1,full); nmoving++;
          if(m%p==0,noverlap++);
          if(full,nfull++,nlarge++)
        );
        for(k=1,#newpr,
          my(p=newpr[k]);
          if(kronecker(2*d,p)!=-1,error("tail was not inert"));
          nxs+=check_local(aa,bb,d,m,p,0,1); ninert++; nfull++
        )
      )
    )));
    print("b=",b," d=",d," Y=",Y," moving primes=",moving,
          " signed twists=",rows_here," signs=both curves=both")
  );
  print("PASS signed twist rows=",nrows," moving local checks=",nmoving,
        " of which overlap=",noverlap," new inert local checks=",ninert);
  print("PASS full nonzero residue enumerations=",nfull,
        " two-squareclass enumerations at p=80420113=",nlarge,
        " exact rational x tests=",nxs);
  print("All valuations and lifts are covered by the unique-minimum / nonsquare-discriminant certificates.")
};

iferr(run(), e, print("FAIL ",e); quit(1));
