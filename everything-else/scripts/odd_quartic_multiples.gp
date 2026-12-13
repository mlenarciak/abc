\\ Odd multiples on E_D: y^2=x^3+D^2*x, D=sf(r^4+s^4).
\\ Factorizations below are restricted to the small indices and the starting row.
om_check(test, message) = if(!test,error(message));

om_seed(r,s) = {
  my(F=r^4+s^4,D=core(F),h=sqrtint(F/D),E=ellinit([0,0,0,D^2,0]));
  my(P=[D*(r/s)^2,D^2*r*h/s^3]);
  om_check(r>s && gcd(r,s)==1 && gcd(r*s,6)==1 && D*h^2==F,"invalid initial row");
  om_check(ellisoncurve(E,P),"initial point outside E_D");
  [E,P,D,h]
};

\\ Positive t with t^2=x(nP)/D. Exchanging r_n,s_n leaves h_n unchanged.
om_row(data,n) = {
  my(E=data[1], D=data[3], Q=ellmul(E,data[2],n), t);
  om_check(#Q==2 && Q[1]>0 && issquare(Q[1]/D,&t),"odd multiple outside square chart");
  my(r=numerator(t),s=denominator(t),h=abs(Q[2])*s^3/(D^2*r));
  om_check(gcd(r,s)==1 && gcd(r*s,6)==1 && type(h)=="t_INT" && h>0
           && r^4+s^4==D*h^2,"lift of odd multiple to quartic");
  [h,r*s*abs(r-s)*(r+s)/4]
};

\\ Strip all valuations of h_n whose primes already divide an earlier h_m.
\\ Only gcds with earlier terms are needed, including when h_n has thousands of digits.
om_new_part(H,n) = {
  my(old=1, fresh=H[n], g);
  forstep(m=1,n-2,2,old=lcm(old,gcd(H[n],H[m])));
  while((g=gcd(fresh,old))>1,fresh/=g);
  fresh
};

\\ Let F_a contain every full prime power at its first positive odd index a.
\\ Its radical is the product of those new primes. Once we check that the
\\ support of L_n equals that of prod_{a|n} F_a, the quotient below equals
\\ (L_n/rad(L_n))/prod_{a|n} U_a in (3), with no large factorization.
om_linear_quotients(A,D) = {
  my(bound=#A, L=vector(bound), first=vector(bound), extra=0);
  forstep(n=1,bound,2,
    om_check(gcd(A[n],D/2)==1,"ramified prime on a linear mark");
    L[n]=A[n]/2^valuation(A[n],2);
    first[n]=om_new_part(L,n);
    my(base=1); fordiv(n,a,base*=first[a]);
    my(Q=L[n]/base);
    om_check(type(Q)=="t_INT" && Q>=1 && n%Q==0,"linear quotient must divide n");
    \\ Q | n is small. Check that it introduces no additional prime to base.
    my(f=factor(Q));
    for(j=1,matsize(f)[1],om_check(base%f[j,1]==0,"missing first support"));
    extra+=(Q>1);
  );
  [L,extra]
};

om_in_linear_subgroup(Q,Dq) = (#Q==1 || Q[1]==0 || Q[1]==Dq);

\\ The order in the quotient by C comes from the field group law, independently
\\ of the integer L_n values. C over the algebraic closure has order four.
om_linear_order(Eq,P,Dq) = {
  my(a=ellorder(Eq,P));
  for(i=1,2,
    if(a%2 || !om_in_linear_subgroup(ellmul(Eq,P,a/2),Dq),break);
    a/=2;
  );
  a
};

om_sequence(data,bound) = {
  my(H=vector(bound), linear=vector(bound), nonprimitive=List(), factored=0);
  forstep(n=1,bound,2,
    my(row=om_row(data,n));
    H[n]=row[1]; linear[n]=row[2]
  );
  forstep(n=1,bound,2,
    forstep(m=1,n,2,om_check(gcd(H[m],H[n])==H[gcd(m,n)],"strong divisibility"));
    forstep(m=1,bound,2,om_check(gcd(H[m],linear[n])==1,"quartic/linear cross gcd"));
    my(quotient=1);
    fordiv(n,k,quotient*=H[k]^moebius(n/k));
    my(newpart=om_new_part(H,n), extra=quotient/newpart);
    if(n>1,
      my(good=newpart,g);
      while((g=gcd(good,2*data[3]))>1,good/=g);
      om_check(good>1,"sample lacks a good primitive divisor");
      \\\ Testing all small q avoids factoring the large primitive parts. A
      \\\ violating q would be <4n; this checks every n in the sample.
      forprime(q=2,4*n,
        if(good%q==0,om_check((4*n-q-1)<=0 || (4*n-q-1)^2<=4*q,
                               "primitive-prime Hasse bound"))
      );
      if(n<=5 && #Str(good)<=45,
        my(f=factor(good));
        for(i=1,matsize(f)[1],my(q=f[i,1]);om_check(q%8==1 &&
          (4*n<=q+1 || (4*n-q-1)^2<=4*q),"small-index primitive prime"));
        factored++;
      );
    );
    if(extra!=1,
      om_check(n>1 && extra==vecmax(Vec(factor(n)[,1])),"nonprimitive Moebius mass");
      listput(nonprimitive,[n,extra]);
    );
  );
  my(lin=om_linear_quotients(linear,data[3]));
  [H,Vec(nonprimitive),factored,lin[1],lin[2]]
};

\\ At a good prime classify the reduction by O, (0,0), (+D*i,0), (-D*i,0),
\\ or ordinary. Compare with h_n computed over Q, using a separate group law over F_q.
om_good_reduction(data,H,L) = {
  my(P=data[2], D=data[3], classes=vector(5), hits=0, new_square=0);
  forprime(q=3,401, if(D%q,
    my(Eq=ellinit([0,0,0,D^2,0],q));
    my(start=if(denominator(P[1])%q, [Mod(P[1],q),Mod(P[2],q)],[0]));
    my(Q=start, step=ellmul(Eq,start,2), first=0, a=om_linear_order(Eq,start,Mod(D,q)));
    forstep(n=1,#H,2,
      my(c);
      if(#Q==1,c=1,
         Q[2]!=0,c=5,
         Q[1]==0,c=2,
         om_check(q%8==1 && Q[1]^2==-Mod(D,q)^2,"unexpected nonzero 2-torsion");
         c=if(Q[1]==D*sqrt(Mod(-1,q)),3,4)
      );
      om_check((c==3 || c==4)==(H[n]%q==0),"reduction criterion");
      classes[c]++;
      my(on_linear=(L[n]%q==0));
      om_check(on_linear==(n%a==0) && on_linear==om_in_linear_subgroup(Q,Mod(D,q)),
               "linear first index from the quotient group");
      if(on_linear,
        hits++;
        om_check(valuation(L[n],q)==valuation(L[a],q)+valuation(n/a,q),"linear lifting");
        if(n==a && L[n]%q^2==0,new_square++);
      );
      if(!first && H[n]%q==0,first=n);
      if(first,
        om_check((H[n]%q==0)==(n%first==0),"prime occurrence indices");
        if(n%first==0,om_check(valuation(H[n],q)==valuation(H[first],q)+valuation(n/first,q),
                                "good-prime valuation lifting"));
      );
      Q=elladd(Eq,Q,step);
    );
  ));
  [classes,hits,new_square]
};

\\ Exact Q_q arithmetic with tracked absolute precision. Valuations are
\\ determined whenever they lie strictly below the surviving precision.
\\ A unit x/D makes r_n and s_n q-units, so v_q(h_n)=v_q(y(nP))-2*v_q(D).
\\ For (29,11) at the good prime 17, P reduces to (+/-D*i,0).
\\ Thus the duplication formula gives v(z(2nP))=v(y(nP)) for every odd
\\ n=17^k, with z=-x/y. The integral formal group satisfies [17](z)=
\\ 17*z+O(z^3): negation acts by -z, eliminating the quadratic term.
\\ At v(z)>=1 this raises the valuation exactly by one for every k.
om_powers(r,s,q,expected) = {
  my(data=om_seed(r,s), E=data[1], D=data[3], P=data[2], prec=180);
  my(Pq=[P[1]+O(q^prec),P[2]+O(q^prec)], profile=vector(13));
  for(k=0,12,
    my(Q=ellmul(E,Pq,q^k));
    om_check(#Q==2 && valuation(Q[1]/D,q)==0 && padicprec(Q[1]/D,q)>0,
             "q-adic point outside unit chart");
    my(v=valuation(Q[2],q));
    om_check(v<padicprec(Q[2],q),"insufficient q-adic precision");
    if(D%q,
      my(double=ellmul(E,Q,2),z=-double[1]/double[2]);
      om_check(valuation(z,q)==v && v<padicprec(z,q),"formal parameter at the doubled point");
    );
    profile[k+1]=v-2*valuation(D,q);
    om_check(profile[k+1]==expected+k,"q-adic lifting profile");
  );
  print("seed ",[r,s],", q=",q,", v_q(h_(q^k)), k=0..12: ",profile);
};

\\ Two first-appearance powers on different linear marks. The first is in
\\ a denominator, the second is in a difference of normalized slopes.
om_linear_witness(r,s,n,q,u,v,mark,e) = {
  my(data=om_seed(r,s),t);
  om_check(issquare(ellmul(data[1],data[2],n)[1]/data[3],&t),"witness slope is not a square");
  om_check(max(numerator(t),denominator(t))==u && min(numerator(t),denominator(t))==v,
           "first-square witness coordinates");
  forstep(m=1,n-2,2,om_check(om_row(data,m)[2]%q!=0,"earlier linear appearance"));
  om_check(valuation([u,v,(u-v)/2,(u+v)/2][mark],q)==e && valuation(om_row(data,n)[2],q)==e,
           "first-square witness valuation");
  print("linear first power [seed,n,q,v_q(L_n),r_n,s_n] = ",[[r,s],n,q,e,u,v]);
};

om_run() = {
  my(seeds=[[7,1],[7,5],[29,11],[101,49],[5,1]], bound=85, classes=vector(5), factored=0);
  my(linhits=0, firstsq=0, nonunit=0);
  for(i=1,#seeds,
    my(z=seeds[i], data=om_seed(z[1],z[2]), res=om_sequence(data,bound), H=res[1]);
    my(localchecks=om_good_reduction(data,H,res[4]));
    classes+=localchecks[1]; linhits+=localchecks[2]; firstsq+=localchecks[3];
    factored+=res[3]; nonunit+=res[5];
    if(i==2,
      om_check(data[3]==2*17*89 && H[1]==1 && valuation(H[17],17)==1 && valuation(H[51],17)==1
               && valuation(H[85],17)==1,"ramified first occurrence and multiples")
    );
    if(i==3 || i==4,
      om_check(H[1]==17 && valuation(H[17],17)==2 && setsearch(Set(res[2]),[17,17]),
               "nonprimitive 17 at n=17")
    );
    if(i==4,om_check(data[3]==2*17*11177,"ramified overlap"));
    if(i==5,
      om_check(H[1]%17 && H[3]%17 && H[5]%17==0
               && valuation(H[85],17)==valuation(H[5],17)+1
               && setsearch(Set(res[2]),[85,17]),"nonprimitive 17 at composite index 85")
    );
    print("seed ",z,", odd n <= ",bound,", digits of final h_n=",#Str(H[bound]),
          ", nonprimitive Moebius factors [n,p]=",res[2]);
  );
  print("cross gcds checked for all odd m,n through ",bound,"; ",factored, " small-index primitive parts fully factored");
  om_check(vecmin(classes)>0,"a reduction class was not exercised");
  print("good-prime reductions through q=401 [O,(0,0),(+D*i,0),(-D*i,0),ordinary] = ",classes);
  print("linear side [all-prime quotient tests, nonunit quotients, q<=401 incidences, squared first appearances] = ",
        [#seeds*((bound+1)/2),nonunit,linhits,firstsq]);
  om_linear_witness(7,1,3,11,5031593,2163601,2,2);
  om_linear_witness(5,1,5,19,593593573474823,535323500233075,3,3);
  om_powers(7,5,17,0); om_powers(101,49,17,1); om_powers(29,11,17,1);
};

om_run();

om_weight_normalization() = {
  for(k=1,32,
    my(r=2^(2*k)+1,A=r*(r^2-1)/4,w=valuation(A,2));
    om_check(gcd(r,6)==1 && w==2*k-1 && (r^4/A)*2^(w-1)==r^3/(r+1),
             "global weight at a varying seed");
  );
  print("global weight: archimedean and dyadic factors multiply to r^3/(r+1) on 32 seeds");
};
om_weight_normalization();

om_double_heights() = {
  my(rows=0);
  forstep(r=3,71,2,forstep(s=1,r-2,2,
    if(gcd(r,s)>1 || gcd(r*s,6)>1,next);
    my(data=om_seed(r,s),h=data[4],x=ellmul(data[1],data[2],2)[1]);
    om_check(numerator(x)==((r^4-s^4)/2)^2 && denominator(x)==(r*s*h)^2,"reduced seed double");
    om_check(numerator(x)>(r+s)^2*data[3]*h^2,"seed double height");
    rows++;
  ));
  my(E=ellinit([0,0,0,510^2,0]),P=[850,28900]);
  om_check(ellisoncurve(E,P) && ellmul(E,P,2)==[64,4112] && ellorder(E,P)==0 &&
           ellmul(E,P,4)[1]==4096128001/4227136 && 16*64<5*510,"general-point height counterexample");
  print("reduced doubled abscissas for ",rows," primitive seeds; general point on E_510 doubles to x=64");
};
om_double_heights();
