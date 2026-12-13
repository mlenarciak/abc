\\ Local and global checks for Note 55.

check_local_towers() = {
  my(data = [[5,1,0], [61,3,2], [109,27,18], [149,37,5], [197,49,21],
             [269,67,42], [389,97,65], [509,127,99], [557,139,127],
             [653,163,105], [677,169,23], [797,199,103]]);
  my(q, t, a, root, step, modulus, candidates, support = 5*3*61*109);
  my(survival = 1/6 * (1 - 61/186 - 109/2970));
  if(1-survival != 123481/138105, error("three-prime density"));
  foreach(data, row,
    [q,t,a] = row;
    if(!isprime(q) || q%8 != 5, error("witness prime"));
    if(znorder(Mod(29,q)^512) != t, error("initial period"));
    if(lift(1 + 169*Mod(29,q)^(454+512*a)) != 0, error("initial hit"));
    if(znorder(Mod(29,q^3)^512) != t*q^2, error("order lifting"));
    root = a; step = t; modulus = q;
    for(k = 1, 3,
      modulus *= q;
      candidates = select(j -> lift(1+169*Mod(29,modulus)^(454+512*j))==0,
                          vector(q,i,root+(i-1)*step));
      if(#candidates != 1, error("wrong number of lifts"));
      root = candidates[1]; step *= q;
    );
    if(q > 109,
      if(gcd(q*t,support) != 1, error("period overlap"));
      support *= q*t;
      survival *= 1-q/(t*(q+1));
    );
  );
  if((18%3)==2, error("first two composite periods overlap"));
  if(1-survival != 8951634090686986388731966176243573677/9894724671242132632094676219478623600,
    error("twelve-prime density"));
  print("Twelve valuation towers checked through the fourth power. Union density ", 1-survival, ".");
};

check_conics() = {
  my(U, F, fac, obstruct, M, point, counts = [0,0]);
  forstep(b = 1, 13, 2,
    U = 13*29^b;
    F = U^2+1;
    fac = factor(F);
    obstruct = select(i -> fac[i,1]%8==5 && fac[i,2]%2, [1..matsize(fac)[1]]);
    M = matdiagonal([1,-F,-377]);
    point = qfsolve(M);
    if(#obstruct,
      if(type(point)!="t_INT" || !setsearch(Set(vector(#obstruct,i,fac[obstruct[i],1])),point),
        error("unexpected obstruction from qfsolve"));
      counts[1]++,
      if(type(point)!="t_COL" || point~*M*point!=0 || !point[3],
        error("invalid rational point"));
      counts[2]++;
    );
  );
  if(vecmin(counts)<1, error("missing soluble or insoluble control"));
  print("Seven odd-exponent controls, including ", counts[1], " with a local obstruction and ", counts[2], " with a rational point.");
};

check_finite_escape() = {
  my(seed = 1+169*29^6, eligible = select(q -> q%8==5 && q!=29, primes([2,1000])));
  my(modulus=1, power, endpoint, b, xval);
  if(seed != 2*5^4*80420113 || !isprime(80420113), error("control factorization"));
  foreach(eligible, q,
    power = q^(1+valuation(seed,q));
    modulus = lcm(modulus, znorder(Mod(29,power)));
  );
  endpoint = chinese(Mod(3,modulus), Mod(227,256));
  b = lift(endpoint);
  if(valuation(modulus,2)>2 || b%256!=227, error("no benchmark progression"));
  foreach(eligible, q,
    power=q^(1+valuation(seed,q));
    xval=lift(1+169*Mod(29,power)^(2*b));
    if(xval==0 || valuation(xval,q)%2, error("an obstruction survived"));
  );
  print("Simultaneous even-valuation control for all ", #eligible, " eligible primes through 1000 other than 29.");
};

outside_density(limit, start, step) = {
  my(t, count = 0, lower = 1/6);
  forprime(q=7,limit,
    if(q%8==5 && q!=13 && q!=29,
      t=znorder(Mod(29,q)^(512*step));
      if(t%5==0 && (-1/(169*Mod(29,q)^(454+512*start)))^t==1,
        lower -= 1/t;
        count++;
      );
    );
  );
  [count,lower]
};

check_outside_prime() = {
  my(testq=[5,61,101], rows=[85646,71921], wanted=[[3,1,0],[4,1,0]]);
  my(q, v, modulus, z, maxfive = 0, full, fixed);
  forprime(q=7,1000,
    if(q%8==5 && q!=29, maxfive=max(maxfive,valuation(znorder(Mod(29,q)^512),5)));
  );
  if(maxfive != 2, error("5-part of the order periods"));
  for(i=1,#rows, for(h=1,#testq,
    q=testq[h]; v=wanted[i][h]; modulus=q^(v+1);
    z=lift(1+169*Mod(29,modulus)^(454+512*rows[i]));
    if(z==0 || valuation(z,q)!=v || Mod(29,modulus)^(512*114375)!=1,
      error("fixed progression valuation"));
  ));
  full=outside_density(100000,0,1);
  fixed=outside_density(100000,2299,2329);
  if(full[1]!=208 || full[2]<=129/2000, error("outside prime above 100000"));
  if(fixed[1]!=195 || fixed[2]<=6928/100000, error("outside prime on fixed square progression"));
  print("Matched valuations on two classes modulo 114375. The 5-part through 1000 gives outside-prime density at least 1/150.");
  print("Cutoff 100000: 208 relevant order tests on all rows, lower density > 0.0645; 195 on the period-nine 137-square progression, relative lower density > 0.06928.");
};

check_fifth_power_hits() = {
  my(data=[[101,712,2525,1],[821,165950,168305,3],
           [941,125732,221135,1],[1021,246118,260355,0]]);
  my(p,j,h,c,b,U,z);
  if(vector(5,i,lift(1+169*Mod(29,25)^(454+512*(i-1)))) != [15,0,10,20,5],
    error("base classes modulo 25"));
  foreach(data,row,
    [p,j,h,c]=row; b=227+256*j; U=13*Mod(29,p^2)^b;
    if(!isprime(p) || p%20!=1 || j<0 || j>=h || U^2!=-1 ||
        znorder(Mod(29,p^2)^512)!=h, error("least square hit"));
    z=Mod(29,p)^((p-1)/5);
    if(z==1 || z^c!=Mod(13,p)^((p-1)/5) || (2+c+j)%5 ||
        (13*Mod(29,p)^3)^((p-1)/5)==1, error("fifth-power signature"));
    if(valuation(lift(1+169*Mod(29,25)^(2*b)),5)!=1, error("valuation at 5"));
  );
  print("Four least square hits realize the predicted fifth-power classes, including 101 and 941 at j = 2 mod 5.");
};

check_local_towers();
check_conics();
check_finite_escape();
check_outside_prime();
check_fifth_power_hits();

check_odd_index_classes()={
  my(samples=[[30781,169271415,236859795],[51241,147378960,328198605],
              [84121,813026955,884532315]],p,j,h,t);
  forprime(q=5,101,
    if(q%8==5 && q!=13 && q!=29,
      t=znorder(Mod(29,q)^512);
      my(hits=select(k->1+169*Mod(29,q)^(454+512*k)==0,vector(t,i,i-1)));
      if((q==5 && (t!=1 || hits!=[0])) ||
         ((q==37 || q==53) && #hits) ||
         (q==61 && (t!=3 || hits!=[2])) ||
         (q==101 && (t!=25 || hits!=[12])),error("ordinary residue classes"))
    )
  );
  for(j=0,74,
    if(setsearch([0,3,4],j%5) && j%3!=2,
      if(valuation(lift(1+169*Mod(29,25)^(454+512*j)),5)!=1,error("five valuation"))
    )
  );
  foreach(samples,row,
    [p,j,h]=row;
    if(!isprime(p) || p%60!=1 || znorder(Mod(29,p)^((p-1)/15))!=15 ||
       (13*Mod(29,p)^227)^((p-1)/15)!=1 || j%15!=0,error("prime-side class"));
    if(j<0 || j>=h || znorder(Mod(29,p^2)^512)!=h ||
       1+169*Mod(29,p^2)^(454+512*j)!=0,error("first square hit"));
  );
  print("Six classes modulo 15 force an exterior prime above 101. Three least square hits verified.");
};
check_odd_index_classes();
