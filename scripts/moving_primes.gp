\\ Exact checks for the signed integer row and its two local norm equations.
\\ Matrices are stored with integer bit entries and tested over F_2.
mp_check(test, message) = if(!test, error(message));
mp_rad(n) = { my(f=factor(n)); prod(i=1,matsize(f)[1],f[i,1]) };
mp_bit(x,p) = {
  my(symbol = kronecker(lift(x),p));
  mp_check(symbol != 0, "zero quadratic residue symbol");
  (1-symbol)/2
};
mp_in_image(A, b) = matrank(Mod(A,2)) == matrank(Mod(matconcat([A,b]),2));

\\ Representatives a+b*w of norm p in Z[i] or Z[sqrt(-2)].
mp_generator(k,p) = {
  my(g = qfbcornacchia(k,p), a=g[1], b=g[2]);
  if(k==1,
    if(a%2==0,[a,b]=[b,a]);
    if((a+b)%4!=1,a=-a)
  );
  mp_check(a^2+k*b^2==p && a%2==1 && b%2==0, "generator normalization");
  [a,b]
};

\\ Output [common matrix, two right-hand sides, local roots, sign bits, cross matrices].
mp_system(ps) = {
  my(n=#ps, A=matrix(n,n), B=matrix(n,2), roots=matrix(n,2), signbits=vector(n));
  my(cross=vector(2,k,matrix(n,n)), gen=matrix(n,2,i,k,mp_generator(k,ps[i])));
  for(i=1,n,
    my(p=ps[i]);
    mp_check(p%8==1, "prime not 1 modulo 8");
    for(j=1,n,if(i!=j,A[i,j]=mp_bit(ps[j],p)));
    A[i,i]=sum(j=1,n,A[i,j])%2;
    for(k=1,2,
      my(g=gen[i,k], w=-Mod(g[1],p)/g[2]);
      mp_check(w^2==-k, "invalid root");
      roots[i,k]=w;
      my(self=mp_bit(g[1]-g[2]*w,p));
      if(k==1,
        signbits[i]=mp_bit(1+w,p);
        mp_check(self==0, "Gaussian self symbol"),
        mp_check(((p-1)/8+self)%2==signbits[i], "minus-two self symbol")
      );
      for(j=1,n,if(j!=i,cross[k][i,j]=mp_bit(gen[j,k][1]-gen[j,k][2]*w,p)));
      B[i,k]=(signbits[i]+sum(j=1,n,cross[k][i,j]))%2;
    );
  );
  mp_check(A==A~ && cross[1]==cross[1]~ && cross[2]==cross[2]~, "symbol symmetry");
  [A,B,roots,signbits,cross]
};

mp_marks(r,s,J) = {
  my(m=[r,s,(r-s)/2,(r+s)/2], radicals=vector(4), V=1, E=1);
  for(i=1,4,
    for(j=i+1,4,mp_check(gcd(m[i],m[j])==1,"normalized marks have a common prime"));
    my(f=factor(m[i]));
    radicals[i]=prod(j=1,matsize(f)[1],f[j,1]);
    for(j=1,matsize(f)[1],if(f[j,2]>=2,V*=f[j,1]; E*=f[j,1]^f[j,2]));
  );
  my(triples=[[s,m[3],m[4]],[m[3],m[4],r],[r,s,2*m[4]],[s,2*m[3],r]]);
  mp_check(prod(i=1,4,radicals[i])==J && J*E==prod(i=1,4,m[i])*V && E>=V^2,
    "four-mark identities");
  for(i=1,4,
    my(t=triples[i]);
    mp_check(t[1]+t[2]==t[3] && gcd(t[1],t[2])==1 && 2*t[3]>=r,
      "omitted-mark primitive triple");
    mp_check(mp_rad(t[1]*t[2]*t[3])*radicals[i]<=2*J, "omitted-mark radical");
  );
  my(R=vecsort(radicals));
  mp_check((R[1]*R[2]*R[3])^4<=J^3,"three-radical inequality");
};

mp_orientations(r,s,ps,sys) = {
  my(n=#ps, wr=sys[3], coordinates=[[r^2,s^2],[r*s,(r^2-s^2)/2]]);
  for(k=1,2,
    my(v=vector(n), a=coordinates[k][1], b=coordinates[k][2]);
    for(i=1,n,
      my(w=wr[i,k], divides=(a+b*w==0), conjugate=(a-b*w==0));
      mp_check(divides!=conjugate,"ambiguous actual orientation");
      v[i]=1-divides;
    );
    mp_check(lift(Mod(sys[1]*v~-sys[2][,k],2))==vector(n)~, "actual matrix orientation");
  );
};

mp_pairs(bound) = {
  my(rows=0, exceptions=0, nontrivial=0, maxnullity=0);
  forstep(r=5,bound,2,if(r%3,
    forstep(s=1,r-2,2,if(s%3 && gcd(r,s)==1,
      my(F=r^4+s^4, D=core(F), h=sqrtint(F/D), J=mp_rad(r*s*(r-s)*(r+s)));
      my(ps=Vec(factor(D/2)[,1]), sys=mp_system(ps));
      mp_check(D*h^2==F && D%2==0 && (D/2)%3==1, "quartic normalization");
      mp_marks(r,s,J);
      mp_orientations(r,s,ps,sys);
      my(nul=#ps-matrank(Mod(sys[1],2)));
      nontrivial+=(nul>1); maxnullity=max(nul,maxnullity);
      rows++; exceptions+=((J^2*D)^8<r^63);
    ));
    if(r==511,
      mp_check([rows,exceptions,nontrivial,maxnullity]==[13336,47,4980,4], "r <= 511 census");
      print("r <= 511: ",rows," admissible rows, ",exceptions," weight exceptions at 1/16, ",
            nontrivial," with nullity > 1, maximum nullity ",maxnullity);
    );
  ));
  mp_check(bound==1023 && [rows,exceptions,nontrivial,maxnullity]==[53023,82,20424,4], "full row census");
  print("r <= ",bound,": ",rows," admissible rows, ",exceptions," weight exceptions at 1/16, ",
        nontrivial," with nullity > 1, maximum nullity ",maxnullity);
};

mp_witness() = {
  my(r=32195,s=18349,J=mp_rad(r*s*(r-s)*(r+s)),D=1149506,h=1016489);
  mp_check(gcd(r,s)==1 && gcd(r*s,6)==1 && r>s, "witness admissibility");
  mp_check(J==318999325223670 && D==2*17*33809 && issquarefree(D) && isprime(h)
             && r^4+s^4==D*h^2 && (J^2*D)^8<r^63, "1/16 witness");
  mp_marks(r,s,J); mp_orientations(r,s,[17,33809],mp_system([17,33809]));
  print("weight witness [r,s,J,D,h] = ",[r,s,J,D,h]);
};

mp_candidates() = {
  my(pr=select(p->p%8==1,primes([2,1000])), tested=0, fail1=0, fail2=0, both=0);
  for(i=1,#pr,for(j=i+1,#pr,
    my(ps=[pr[i],pr[j]]);
    if(prod(k=1,2,ps[k])%3!=1,next);
    my(sys=mp_system(ps)); if(vecsum(sys[4])%2,next);
    my(g=!mp_in_image(sys[1],sys[2][,1]), m=!mp_in_image(sys[1],sys[2][,2]));
    tested++; fail1+=g; fail2+=m; both+=g*m;
  ));
  my(g=mp_system([17,281]), m=mp_system([41,881]));
  mp_check(g[1]==matrix(2,2) && g[2]==[1,0;1,0] && g[4]==[1,1], "17*281 Gaussian obstruction");
  mp_check(m[1]==matrix(2,2) && m[2]==[0,1;0,1], "41*881 minus-two obstruction");
  mp_check([tested,fail1,fail2,both,fail1+fail2-both]==[169,36,35,16,55], "candidate census");
  print("two-prime candidates through 1000 [eligible, Gaussian fails, minus-two fails, both fail, union] = ",
        [tested,fail1,fail2,both,fail1+fail2-both]);
};

mp_vector(n, mask) = vector(n,i,bittest(mask,i-1))~;

\\ Exhaust all ell and old right-hand sides. The last equation is forced by
\\ the eligible total sign. The square of the one-system count enumerates
\\ ordered pairs of independent right-hand sides for the two norm equations.
mp_elimination(A0) = {
  my(n=matsize(A0)[1], mass=0);
  for(mask=0,2^n-1,
    my(ell=mp_vector(n,mask), T=lift(Mod(A0+matdiagonal(Vec(ell)),2)));
    my(full=matrix(n+1,n+1));
    for(i=1,n,
      for(j=1,n,full[i,j]=T[i,j]);
      full[i,n+1]=ell[i]; full[n+1,i]=ell[i];
    );
    full[n+1,n+1]=vecsum(ell)%2;
    my(npass=0);
    for(target=0,2^n-1,
      my(y=mp_vector(n,target), z=concat(y,[vecsum(y)%2]~), pass=mp_in_image(T,y));
      mp_check(pass==mp_in_image(full,z), "block elimination");
      mp_check(pass==mp_in_image(T,lift(Mod(y+ell,2))), "conjugation invariance");
      npass+=pass;
    );
    mp_check(npass==2^matrank(Mod(T,2)), "conditional sign count");
    mass+=npass^2;
  );
  if(A0==matrix(n,n),mp_check(mass==5^n && 2^(3*n)==8^n,"independent core mass"));
  mass
};

mp_blocks() = {
  for(n=1,3,
    my(edges=n*(n-1)/2);
    for(graph=0,2^edges-1,
      my(A0=matrix(n,n), bit=0);
      for(i=1,n,for(j=i+1,n,A0[i,j]=bittest(graph,bit); A0[j,i]=A0[i,j]; bit++));
      for(i=1,n,A0[i,i]=sum(j=1,n,A0[i,j])%2);
      mp_check(mp_elimination(A0)>=5^n, "lower bound for the joint passing mass");
    );
  );
  my(masses=vector(5,n,mp_elimination(matrix(n,n))));
  mp_check(masses==[5,25,125,625,3125], "unlinked core masses");
  print("joint favorable sign assignments for zero core, k=1..5: ",masses,
        " out of 8^k; all symmetric zero-row-sum core matrices tested through k=3");
};

\\ A finite prime census exercises the block reduction with genuine cross-symbols.
\\ The field-theoretic equidistribution assertion is separate from this check.
mp_fixed_core() = {
  my(ps=[17,89], old=mp_system(ps), bound=50000, eligible=0, pass=0, hist=vector(4));
  mp_check(old[1]==matrix(2,2), "17 and 89 must be mutual quadratic residues");
  forprime(q=3,bound,
    if(q%8!=1 || (17*89*q)%3!=1 || q==17 || q==89,next);
    my(sys=mp_system(concat(ps,[q])));
    if(vecsum(sys[4])%2,next);
    my(ell=vector(2,i,sys[1][i,3])~, T=matdiagonal(Vec(ell)), joint=1);
    for(k=1,2,
      my(c=vector(2,i,sys[5][k][i,3])~, y=lift(Mod(old[2][,k]+c,2)));
      my(reduced=mp_in_image(T,y));
      mp_check(reduced==mp_in_image(sys[1],sys[2][,k]), "actual fixed-core block");
      joint*=reduced;
    );
    eligible++; pass+=joint; hist[1+ell[1]+2*ell[2]]++;
  );
  mp_check([eligible,pass,hist]==[304,124,[70,76,68,90]], "fixed-core census");
  print("core [17,89], q <= ",bound,": eligible=",eligible,", pass=",pass,
        ", eligible counts by ell=",hist);
};

mp_mark_squares(n,value) = {
  my(f=factor(n));
  for(i=1,matsize(f)[1],if(f[i,1]!=2 && mp_bit(value,f[i,1]),return(0)));
  1
};

\\ On a common squareclass the four split-place ratios are squares. Odd
\\ multiples supply represented rows, while a separate candidate tests rejection.
mp_relative() = {
  my(refs=[[7,5],[5,1],[7,1]], cells=0, incidences=0, signs=0);
  my(split=select(q->q%8==1,primes([17,997])));
  my(roots=apply(q->apply(lift,polrootsmod('x^4+1,q)),split));
  foreach(refs,ref,
    my(r0=ref[1],s0=ref[2], cf=core(r0^4+s0^4,1), D=cf[1], d=D/2);
    my(E=ellinit([0,0,0,D^2,0]), P=[D*(r0/s0)^2,D^2*r0*cf[2]/s0^3]);
    forstep(n=3,47,2,
      my(Q=ellmul(E,P,n),u);
      mp_check(issquare(Q[1]/D,&u),"odd multiple outside squareclass");
      my(r=max(numerator(u),denominator(u)),s=min(numerator(u),denominator(u)),delta=r*s0-r0*s);
      mp_check(gcd(r,s)==1 && gcd(r*s,6)==1 && issquare((r^4+s^4)/D),"represented control");
      if([r%8,s%8]!=[r0%8,s0%8] || delta%d,next);
      cells++;
      forprime(q=17,30000,
        if(q%8!=1 || d%q==0 || delta%q,next);
        mp_check(!mp_bit(if(s%q,s*s0,r*r0),q),"determinant-prime sign");
        incidences++;
      );
      for(j=1,#split,
        my(q=split[j]); if(d%q==0,next);
        foreach(roots[j],t,my(a=(r-t*s)*(r0-t*s0));
          if(a%q,mp_check(!mp_bit(a,q),"split-place sign"); signs++));
      );
    );
  );
  mp_check([cells,incidences,signs]==[6,52,858],"relative positive controls");
  my(r=450513271, s=3437, d=1513, q=41, F=r^4+s^4, value=F/(2*d));
  mp_check(gcd(r,s)==1 && [r%24,s%24]==[7,5] && 5*r-7*s==24*q*d^2,"relative negative control");
  mp_check(type(value)=="t_INT" && !mp_bit(value,17) && !mp_bit(value,89) && !mp_bit(value,q),
           "quartic square residues at the three primes");
  mp_check(mp_bit(5*s,17)==0 && mp_bit(5*s,89)==0 && mp_bit(5*s,q)==1,"auxiliary-only rejection");
  mp_check(mp_mark_squares(r,2*d) && mp_mark_squares(s,2*d) &&
           mp_mark_squares((r-s)/2,d) && mp_mark_squares((r+s)/2,d),"odd linear-mark primes");
  print("relative square: ",cells," represented controls, ",incidences,
        " determinant-prime incidences, ",signs," split-place signs; candidate rejected at 41");
};

\\ Product ordering with both prime factors moving, and the two smallest
\\ constants obtained by enumerating every symmetric binary matrix.
mp_product_ordered() = {
  my(bound=10^7, eligible=0, passing=0);
  forprime(p=17,sqrtint(bound),if(p%8==1,
    forprime(q=p+1,bound\p,if(q%8==1 && p*q%3==1,
      my(sys=mp_system([p,q]));
      if(vecsum(sys[4])%2,next);
      eligible++;
      passing+=mp_in_image(sys[1],sys[2][,1]) && mp_in_image(sys[1],sys[2][,2]);
    ));
  ));
  mp_check([eligible,passing]==[13341,8447],"product-ordered semiprimes");
  my(b=vector(2,n,
    my(bits=n*(n+1)/2, total=0);
    for(mask=0,2^bits-1,
      my(S=matrix(n,n),j=0);
      for(u=1,n,for(v=u,n,S[u,v]=bittest(mask,j); S[v,u]=S[u,v]; j++));
      total+=4^(matrank(Mod(S,2))-n)
    );
    total/2^bits
  ));
  mp_check(b==[5/8,77/128],"averaged symmetric matrix constants");
  print("d = pq <= ",bound,": eligible=",eligible,", pass=",passing,
        "; limiting matrix fractions for two and three primes: ",b);
};

\\ For odd d, Tunnell's difference 2 R_32(d) - R_8(d) is the
\\ alternating sum of the binary representation counts at d - 8 z^2.
mp_binary_norm_counts(bound) = {
  my(counts=vector(bound+1));
  for(x=0,sqrtint(bound),
    for(y=0,sqrtint((bound-x^2)\2),
      counts[1+x^2+2*y^2]+=(1+(x>0))*(1+(y>0))
    )
  );
  counts
};

mp_tunnell_difference(d,counts) = {
  my(total=counts[1+d]);
  for(z=1,sqrtint(d\8),total+=2*(-1)^z*counts[1+d-8*z^2]);
  total
};

mp_kernel_filters(bound) = {
  my(norms=mp_binary_norm_counts(bound), tally=vector(8), weighted=[0,0]);
  my(seed=mp_system([313]));
  mp_check(5^4+1==2*313 && (313-1)\8%2==1 && seed[2]==matrix(1,2) &&
           mp_tunnell_difference(313,norms)==0,"quartic witness 313");
  mp_check(241795^4+146953^4==2*313*2491034209^2 && gcd(241795,146953)==1,
           "third pair on the same squarefree kernel");
  mp_check(mp_tunnell_difference(17,norms)!=0,"noncongruent control 17");
  forstep(d=17,bound,8,
    my(f=factor(d), ps=Vec(f[,1]));
    if(vecmax(f[,2])==1 && !#select(p->p%8!=1,ps),
      my(sys=mp_system(ps), descend=mp_in_image(sys[1],sys[2][,1]) &&
          mp_in_image(sys[1],sys[2][,2]));
      my(theta=(mp_tunnell_difference(d,norms)==0), mod3=(d%3==1));
      my(weight=4^(#ps-matrank(Mod(sys[1],2))-1));
      tally+=[1,descend,theta,descend*theta,mod3,mod3*descend,mod3*theta,mod3*descend*theta];
      weighted+=[weight,weight*descend]
    );
    if(d==49993,
      mp_check(tally==[1479,693,206,175,735,336,103,89] &&
               weighted==[1782,717],"published 50,000 kernel census");
      print("1 < d <= 50000: [all, descent, theta, both, mod3, mod3+descent, mod3+theta, all tests] = ",tally)
    )
  );
  if(bound==10^6,
    mp_check(tally==[24913,11489,2178,1752,12431,5711,1093,878] &&
             weighted==[32614,12398],"million-kernel cutoff")
  );
  print("1 < d <= ",bound,": kernel filter counts = ",tally);
  print("sum 4^r4, all and after both descent equations = ",weighted)
};

mp_pairs(1023);
mp_witness();
mp_candidates();
mp_blocks();
mp_fixed_core();
mp_relative();
mp_product_ordered();
mp_kernel_filters(10^6);
