\\ A prime q outside the odd kernel d that divides the square part h.
\\ Each branch fixes one norm-p factor at every p | d in each quadratic ring.
sp_check(test, message) = if(!test,error(message));
sp_bit(x,p) = {
  my(symbol=kronecker(lift(x),p));
  sp_check(symbol!=0,"symbol taken at a zero residue");
  (1-symbol)/2
};

\\ Choose a+b*w above p for w^2=-k. Record whether the actual pair chooses
\\ its conjugate. Denominators of alpha_1 are units at these odd primes.
sp_branch(r,s,ps) = {
  my(n=#ps, gen=matrix(n,2), e=matrix(n,2));
  for(i=1,n,for(k=1,2,
    my(p=ps[i],g=qfbcornacchia(k,p),a=g[1],b=g[2]);
    if(k==1 && a%2==0,[a,b]=[b,a]);
    sp_check(a^2+k*b^2==p,"generator norm");
    gen[i,k]=[a,b];
    my(w=-Mod(a,p)/b, u=if(k==1,r^2,r*s), v=if(k==1,s^2,(r^2-s^2)/2));
    sp_check((u+v*w==0)!=(u-v*w==0),"ambiguous old orientation");
    e[i,k]=(u+v*w!=0)
  ));
  [gen,e]
};

\\ At the label t=r/s the factors j,w are the roots where alpha_1,alpha_2 vanish.
\\ Return the two residual bits for the selected branch and the two for the reference branch.
sp_bits(t,ps,br) = {
  my(q=t.mod, j=-t^2, w=-2*t/(t^2-1), gen=br[1], e=br[2]);
  sp_check(t^4==-1 && j^2==-1 && w^2==-2,"quartic root correspondence");
  my(z=[j,w], target=[1+j,t], selectbits=vector(2), basebits=vector(2));
  for(k=1,2,
    my(chosen=target[k], base=target[k]);
    for(i=1,#ps,
      my(g=gen[i,k]);
      base*=g[1]-g[2]*z[k];
      chosen*=g[1]-(1-2*e[i,k])*g[2]*z[k];
    );
    selectbits[k]=sp_bit(chosen,q); basebits[k]=sp_bit(base,q);
  );
  [selectbits,basebits]
};

sp_labels(q,ps,br) = {
  sp_check(q%8==1 && !setsearch(Set(ps),q),"test prime outside domain");
  my(t=znprimroot(q)^((q-1)/8), labels=List());
  forstep(i=1,7,2,if(sp_bits(t^i,ps,br)[1]==[0,0],listput(labels,lift(t^i))));
  my(v=vecsort(Vec(labels)), d=prod(i=1,#ps,ps[i]));
  if(kronecker(d,q)==-1,sp_check(#v==1,"unique local label"),
                         sp_check(#v==0 || #v==4,"all or no labels"));
  v
};

sp_factor_row(r,s) = {
  my(f=factor(r^4+s^4), ps=List(), qs=List(), h=1);
  sp_check(f[1,1]==2 && f[1,2]==1,"2-adic normalization");
  for(i=2,matsize(f)[1],
    my(p=f[i,1], exponent=f[i,2]);
    if(exponent%2,listput(ps,p),listput(qs,p));
    h*=p^(exponent\2);
  );
  [Vec(ps),Vec(qs),h]
};

sp_actual(r,s,ps,qs) = {
  my(br=sp_branch(r,s,ps), n=#ps, m=#qs);
  my(L=matrix(m,n), Y=matrix(m,2), counts=vector(m));
  for(v=1,m,
    my(q=qs[v], t=Mod(r,q)/s, bits=sp_bits(t,ps,br), labs=sp_labels(q,ps,br));
    sp_check(bits[1]==[0,0] && setsearch(labs,lift(t)),"actual slope excluded");
    sp_check((Mod(r,q^2)/s)^4==-1,"actual label modulo q squared");
    counts[v]=#labs;
    for(i=1,n,L[v,i]=sp_bit(ps[i],q));
    for(k=1,2,Y[v,k]=bits[2][k]);
  );
  \\ Each k uses one common old orientation for all the new primes of this row.
  sp_check(lift(Mod(L*br[2]-Y,2))==matrix(m,2),"stacked orientation equations");
  counts
};

\\ On the normalized four marks, recover the excess of powers above the radical
\\ and an integral squarefree core giving the congruent-number curve.
sp_linear_core(r,s) = {
  my(A0=r*s*((r-s)/2)*((r+s)/2), f=factor(A0), M=core(A0), J=1, B=1);
  for(i=1,matsize(f)[1],
    J*=f[i,1]; B*=f[i,1]^((f[i,2]-1)\2);
  );
  sp_check(J^2*B^2==A0*M, "linear support square identity");
};

sp_corpus(bound) = {
  my(rows=0, incidences=0, single=0, allfour=0, stacked=0, overlap=0);
  forstep(r=5,bound,2,if(r%3,
    forstep(s=1,r-2,2,if(s%3 && gcd(r,s)==1,
      my(f=sp_factor_row(r,s), ps=f[1], qs=f[2], h=f[3]);
      if(r<=511,sp_linear_core(r,s));
      rows++; overlap+=sum(i=1,#ps,h%ps[i]==0);
      if(#qs,
        my(counts=sp_actual(r,s,ps,qs));
        incidences+=#qs; stacked+=(#qs>=2);
        single+=sum(i=1,#qs,counts[i]==1); allfour+=sum(i=1,#qs,counts[i]==4);
      );
    ))
  ));
  sp_check([rows,incidences,single,allfour,stacked,overlap]==[53023,944,473,471,6,40],"row census");
  print("r <= ",bound," [rows, new prime incidences, one label, four labels, multi-prime rows, excluded overlap incidences] = ",
        [rows,incidences,single,allfour,stacked,overlap]);
};

sp_controls() = {
  my(r=32195,s=18349,f=sp_factor_row(r,s));
  sp_check(f==[[17,33809],[1016489],1016489],"large square-part witness");
  my(br=sp_branch(r,s,f[1]), labs=sp_labels(f[3],f[1],br));
  sp_check(labs==[756898] && lift(Mod(r,f[3])/s)==756898,"unique large-prime label");
  sp_actual(r,s,f[1],f[2]);
  print("large witness q=",f[3],", actual label=",lift(Mod(r,f[3])/s),", all surviving labels=",labs);

  my(ps=[1201], old=sp_branch(7,1,ps), first=0, previous=List());
  forprime(q=3,1200,if(q%8==1,
    my(v=sp_labels(q,ps,old));
    if(!#v,first=q;break);
    listput(previous,[q,v]);
  ));
  sp_check(first==89 && Vec(previous)==[[17,[15]],[41,[14]],[73,[63]]],"first impossible q for d=1201");
  for(a=0,1,for(b=0,1,
    my(branch=[old[1],matrix(1,2,i,k,if(k==1,a,b))]);
    sp_check(sp_labels(first,ps,branch)==[],"kernel orientation rescues impossible prime")
  ));
  my(other=sp_factor_row(83,17));
  sp_check(other==[[3001],[89],89],"same prime on a different row");
  sp_actual(83,17,other[1],other[2]);
  print("d=1201: first excluded q=89 for all four kernel branches; (r,s)=(83,17) has d=3001 and h=89");
};

sp_fixed_branch() = {
  my(ps=[1201], br=sp_branch(7,1,ps), counts=vector(3), bound=50000);
  forprime(q=3,bound,if(q%8==1 && q!=1201,
    my(n=#sp_labels(q,ps,br));
    counts[if(n==0,1,if(n==1,2,3))]++;
  ));
  sp_check(counts==[483,632,141],"fixed-branch census");
  print("d=1201, q <= ",bound,", counts for [0,1,4] surviving labels = ",counts);
};

sp_two_prime_obstruction() = {
  my(ps=[17,89], qs=[41,113], br=sp_branch(3823,475,ps), sums=matrix(2,2));
  for(i=1,2,
    my(q=qs[i], t=znprimroot(q)^((q-1)/8));
    sp_check(vector(2,j,sp_bit(ps[j],q))==[1,1],"stacked coefficients");
    sums[i,]=sp_bits(t,ps,br)[2];
  );
  sp_check(sums==[0,1;1,1],"inconsistent right-hand sides");
  my(counts=[0,0,0]);
  for(mask=0,15,
    my(e=matrix(2,2,j,k,bittest(mask,2*(k-1)+j-1)), branch=[br[1],e]);
    my(u=(#sp_labels(41,ps,branch)>0),v=(#sp_labels(113,ps,branch)>0));
    counts+=[u,v,u*v];
  );
  sp_check(counts==[4,4,0],"simultaneous square-prime obstruction");
  my(witnesses=[[3823,475,41,265721],[84549395,863521,113,129953071633009]]);
  for(i=1,2,
    my(row=witnesses[i], r=row[1], s=row[2], q=row[3], h=row[4]);
    sp_check(gcd(r,s)==1 && gcd(r*s,6)==1 && r>s, "individual occurrence admissibility");
    sp_check(r^4+s^4==2*1513*h^2 && h%q==0,"individual occurrence norm");
    sp_actual(r,s,ps,[q]);
  );
  my(linear=[[131704675765,44167239503,41,9],[23662116049,10666662685,113,15]]);
  for(i=1,2,
    my(row=linear[i], r=row[1], s=row[2], q=row[3], j=Mod(row[4],q));
    sp_check(r>s && gcd(r,s)==1 && gcd(r*s,6)==1 && (r^4+s^4)%3026==0
             && issquare((r^4+s^4)/3026),
             "linear occurrence on the indicated kernel");
    sp_check(valuation(if(i==1,r,s),q)==1 && valuation(r*s*(r^2-s^2)/4,q)==1,
             "first power in an individual linear mark");
    sp_check(j^2==-1 && sp_bit(j,q)==0 && sp_bit(1+j,q)==0 && sp_bit(1513,q)==0,
             "same Gaussian test across all linear and quartic marks");
  );
  print("d=1513, q=41,113: required orientation sums [Gaussian, minus-two] are ",sums,
        "; each prime occurs on a verified row, zero common branches");
};

sp_curve_control() = {
  my(r=7,s=1,A0=r*s*((r-s)/2)*((r+s)/2), M=core(A0), E=ellinit([0,0,0,-M^2,0]));
  my(P=[M*r/s,2*M^2*sqrtint(A0/M)/s^2]);
  sp_check(M==21 && ellisoncurve(E,P) && ellmul(E,P,2)[1]==625/16, "linear-core point");
  print("normalized linear core at (7,1): M=21, P=",P,", x(2P)=625/16");
};

sp_corpus(1023);
sp_controls();
sp_fixed_branch();
sp_two_prime_obstruction();
sp_curve_control();
