\\ First appearances on the four normalized linear marks of odd elliptic multiples.
fl_check(test,message) = if(!test,error(message));

fl_seed(r,s) = {
  my(F=r^4+s^4,D=core(F),h=sqrtint(F/D),P=[D*(r/s)^2,D^2*r*h/s^3]);
  fl_check(F==D*h^2 && gcd(r,s)==1 && gcd(r*s,6)==1 && r>s,"invalid seed");
  [D,P]
};
fl_reduce(P,q) = if(denominator(P[1])%q,[Mod(P[1],q),Mod(P[2],q)],[0]);
fl_in_C(Q,Dq) = (#Q==1 || Q[1]==0 || Q[1]==Dq);

\\ Divide the order by the order of its intersection with C of order four.
fl_first(E,P,Dq) = {
  my(a=ellorder(E,P));
  for(i=1,2,
    if(a%2 || !fl_in_C(ellmul(E,P,a/2),Dq),break);
    a/=2;
  );
  a
};

fl_finite(seeds,bound) = {
  my(three=vector(3), seven=vector(3));
  foreach(seeds,seed,
    my(data=fl_seed(seed[1],seed[2]), D=data[1]);
    forprime(q=3,bound,if(q%4==3 && D%q,
      my(E=ellinit([0,0,0,D^2,0],q), P=fl_reduce(data[2],q), Dq=Mod(D,q));
      my(a=fl_first(E,P,Dq), Q=ellmul(E,P,a), chi=kronecker(D,q));
      fl_check(ellcard(E)==q+1 && fl_in_C(Q,Dq),"finite group and first index");
      if(q%8==3,
        fl_check(a%2 && ((q+1)/4)%a==0,"odd first index at q=3 mod 8");
        if(chi==1,
          fl_check(#Q==1 || Q==[Mod(0,q),Mod(0,q)],"expected O or (0,0)");
          three[if(#Q==1,1,2)]++,
          fl_check(#Q==2 && Q[1]==Dq && ellmul(E,Q,2)==[Mod(0,q),Mod(0,q)],
                   "expected a half of (0,0) with positive abscissa");
          three[3]++
        ),
        my(orderP=ellorder(E,P), two=valuation(orderP,2));
        if(chi==-1,
          fl_check(kronecker(2*D,q)==-1 && two==valuation(q+1,2) && a%2==0,
                   "no odd first index in the nonsquare case at q=7 mod 8");
          seven[1]++,
          fl_check((a%2==1)==(two<=2),"square case at q=7 mod 8");
          seven[if(a%2,2,3)]++
        )
      )
    ));
  );
  fl_check(three==[387,404,764] && seven==[768,508,264],"finite-group census");
  print("q <= ",bound,", q=3 mod 8 [O,(0,0),positive half] = ",three);
  print("q=7 mod 8 [nonsquare, square with odd hit, square without odd hit] = ",seven);
};

fl_seven() = {
  my(q=7, d=fl_seed(5,1), D=d[1], E=ellinit([0,0,0,D^2,0],q), P=fl_reduce(d[2],q));
  fl_check(kronecker(2*D,q)==-1 && fl_first(E,P,Mod(D,q))%2==0
           && ellmul(E,P,2)[1]==-Mod(D,q),"q=7 negative half on doubling");
  for(i=1,2,
    my(r=[13,29][i], sign=[-1,1][i], g=fl_seed(r,1), Dq=Mod(g[1],q));
    my(Eq=ellinit([0,0,0,g[1]^2,0],q), Q=fl_reduce(g[2],q));
    fl_check(kronecker(2*g[1],q)==1 && Mod(r,q)==sign && Q[1]==Dq
             && fl_first(Eq,Q,Dq)==1,"q=7 positive halves and signed slopes");
  );
  print("q=7: seed [5,1] doubles to x=-D; seeds [13,1],[29,1] reach x=D with slopes -1,+1");
};

fl_N(t)=t*(t^8-6*t^4-3);
fl_G(t)=3*t^8+6*t^4-1;
fl_H(t)=fl_N(t)+fl_G(t);

fl_hensel(depth) = {
  my(pol=fl_H('x), dp=deriv(pol),q=11);
  fl_check(subst(pol,'x,2)==1177 && subst(dp,'x,2)==5085 && 5085%q!=0,"Hensel starting data");
  for(e=1,depth,
    my(u=2, target=q^e);
    for(k=1,e,
      my(modulus=q^k, diff=target-fl_H(u));
      fl_check(diff%modulus==0,"Hensel residue");
      u+=modulus*lift(Mod(diff/modulus,q)/subst(dp,'x,u));
    );
    my(modulus=q^(e+1));
    fl_check((fl_H(u)-target)%modulus==0,"prescribed final residue");
    for(i=1,2,
      my(sign=[1,-1][i], r=lift(chinese(Mod(sign*u,modulus),Mod(1,6))));
      fl_check(r>1 && r%6==1 && valuation(r*(r-1)*(r+1),q)==0,"seed has no earlier linear mark");
      my(N=fl_N(r),G=fl_G(r),F=r^4+1);
      fl_check(G%q && (N+sign*G-sign*target)%modulus==0,"exact signed numerator");
      \\ F=D*h^2 gives a rational change of scale (x,y) -> (h^2*x,h^3*y).
      \\ This computes the actual tripled slope without factoring the large F.
      my(E=ellinit([0,0,0,F^2,0]), P=[F*r^2,F^2*r], Q=ellmul(E,P,3), t);
      fl_check(ellisoncurve(E,P) && issquare(Q[1]/F,&t) && t==abs(N/G),"actual tripled slope");
      my(U=max(numerator(t),denominator(t)), V=min(numerator(t),denominator(t)));
      fl_check(gcd(U,V)==1 && gcd(U*V,6)==1 && gcd(U*V,q)==1,"reduced tripled coordinates");
      fl_check(valuation((U+sign*V)/2,q)==e && valuation((U-sign*V)/2,q)==0,
               "wrong first marked valuation after reduction");
    );
  );
  print("q=11: exact depth 1..",depth," on each of the plus and minus half-marks at first index 3");
};

\\ Recover v_q(A_0) from x=D*(r/s)^2. For unit x/D the two half-marks
\\ contribute v_q(x/D-1); a nonunit slope instead contributes |v_q(x/D)|/2.
fl_padic_mark(Q,D,q) = {
  fl_check(#Q==2,"point at infinity on the rational orbit");
  my(x=Q[1]/D,v=valuation(x,q));
  fl_check(v<padicprec(x,q),"insufficient precision for slope");
  if(v!=0,return(abs(v)/2));
  my(z=x-1);
  fl_check(valuation(z,q)<padicprec(z,q),"insufficient precision for half-mark");
  valuation(z,q)
};

fl_reindex() = {
  my(data=fl_seed(5,1), D=data[1], P=data[2], E=ellinit([0,0,0,D^2,0]));
  my(ps=[83,131], idx=[21,33], powers=[4,3], M=7*11*83^4*131^3, vals=vector(2));
  for(i=1,2,
    my(q=ps[i],a=idx[i],Eq=ellinit([0,0,0,D^2,0],q), Pr=fl_reduce(P,q), Dq=Mod(D,q));
    fl_check(fl_first(Eq,Pr,Dq)==a && fl_first(Eq,ellmul(Eq,Pr,M),Dq)==3 &&
             a/gcd(a,M)==3,"two first indices after reindexing");
    my(t); fl_check(issquare(ellmul(E,P,a)[1]/D,&t),"original slope");
    my(r=numerator(t),s=denominator(t), base=valuation(r*s*(r-s)*(r+s)/4,q));
    my(Pq=[P[1]+O(q^240),P[2]+O(q^240)], newP=ellmul(E,Pq,M));
    fl_check(fl_padic_mark(newP,D,q)==0,"reindexed seed hits too soon");
    vals[i]=fl_padic_mark(ellmul(E,newP,3),D,q);
    fl_check(vals[i]==base+powers[i] && base>0,"lifted first linear prime");
    fl_check(fl_padic_mark(ellmul(E,newP,3*q),D,q)==vals[i]+1,"subsequent linear lift");
  );
  fl_check(vals==[5,4],"exact first-index valuations");
  print("seed [5,1], M=",M,", q=",ps,": old first indices ",idx,
        ", both new first indices 3, valuations ",vals);
};

fl_finite([[5,1],[7,1],[7,5],[29,11],[101,49]],10000);
fl_seven();
fl_hensel(18);
fl_reindex();

\\ Splitting-field calculation for the four first linear marks at index three.
\\ f and B suffice because the other two octics are their reciprocals or reflections.
fl_index_three_frobenius() = {
  my(t='x, yvar='y, f=t^8-6*t^4-3, B=(fl_N(t)+fl_G(t))/(t-1));
  fl_check(type(B)=="t_POL" && fl_N(t)==t*f && fl_G(t)==-t^8*subst(f,t,1/t)
    && fl_N(t)-fl_G(t)==(t+1)*subst(B,t,-t),"four marked factors");
  fl_check(polisirreducible(Mod(1,5)*B) && abs(poldisc(B))==2^30*3^7,
           "B irreducible modulo 5 and discriminant");
  my(root_field=nfinit(subst(B,t,yvar)), with_i=polcompositum(B,t^2+1));
  fl_check(#with_i==1 && poldegree(with_i[1])==16,"degree after adjoining i");
  my(root_i_field=nfinit(subst(with_i[1],t,yvar)));
  my(deg_root=vecsort(apply(poldegree,Vec(nffactor(root_field,B)[,1]))));
  my(deg_i=vecsort(apply(poldegree,Vec(nffactor(root_i_field,B)[,1]))));
  fl_check(deg_root==[1,1,2,2,2] && deg_i==vector(8,j,1),"root-field factor degrees");
  my(split_f=nfsplitting(f), split_B=nfsplitting(B));
  fl_check(poldegree(split_f)==16 && poldegree(split_B)==16,"individual splitting degrees");
  my(comp=polcompositum(split_f,split_B), field_pol=subst(polredbest(comp[1]),t,yvar));
  fl_check(poldegree(field_pol)==32 && polisirreducible(field_pol),"joint splitting field");
  my(K=nfinit(field_pol), rf=Set(Vec(nfroots(K,f))), rb=Set(Vec(nfroots(K,B))));
  fl_check(#rf==8 && #rb==8 && #select(z->subst(f,t,z)!=0,rf)==0
    && #select(z->subst(B,t,z)!=0,rb)==0,"sixteen distinct roots within the two lists");
  my(autos=Set(Vec(nfgaloisconj(K))), counts=Map());
  fl_check(#autos==32,"distinct automorphisms");
  foreach(autos,aut,
    fl_check(subst(field_pol,yvar,Mod(aut,field_pol))==0,"invalid primitive-element image");
    my(fi=apply(z->nfgaloisapply(K,aut,z),rf),bi=apply(z->nfgaloisapply(K,aut,z),rb));
    fl_check(Set(fi)==rf && Set(bi)==rb,"automorphism did not permute both root sets");
    my(key=[sum(j=1,8,fi[j]==rf[j]),sum(j=1,8,bi[j]==rb[j])],old);
    if(mapisdefined(counts,key,&old),mapput(counts,key,old+1),mapput(counts,key,1));
  );
  my(table=Mat(counts));
  fl_check(table==[[0,0],21;[0,8],1;[2,2],8;[8,0],1;[8,8],1],"joint fixed-root counts");
  print("B factor degrees over root field / adjoining i: ",[deg_root,deg_i]);
  print("32 automorphisms, [fixed f-roots,fixed B-roots] and multiplicities: ",table);
};

fl_index_three_frobenius();
