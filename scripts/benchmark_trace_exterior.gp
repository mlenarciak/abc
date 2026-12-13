\\ Exact controls for the F-adic flag on the period-nine trace surface.
\\ Run from the repository root with gp -fq scripts/benchmark_trace_exterior.gp.
\\ The flag is computed over Q(z), including both branches of rho^2-z*rho-1.
\\ Other checks cover the full trace bidegree and the asymptotic strip counts.

need(ok, label) = if(!ok, error(label));

digit(s) = [s,1;1,0];

tracevalue(a,r,f) =
{
  my(h=digit(a)*digit(a*f^3)*digit(a*f)*digit(a*f^2), g=h*h~);
  (a*f^4+r)*g[1,1]+2*g[1,2];
}

formvalue(change, column, tseries, monomials) =
{
  sum(i=1,#monomials, subst(change[i,column],'z,tseries)*monomials[i]);
}

jet(change, column, k, tseries, monomials) =
{
  my(c=lift(polcoef(formvalue(change,column,tseries,monomials),k,'x)));
  [polcoef(c,0,'y), polcoef(c,1,'y)]~;
}

checkfibre(change, target, roots) =
{
  my(f='x+O('x^7), count=matsize(change)[2], evaluations=matrix(2,count));
  my(seed, rseries, aseries, residual, monomials, value, order, pair);
  for(branch=1,2,
    seed=roots[branch];
    need(seed^2-target*seed-1==0,"residue branch on specified fibre");
    rseries=seed+O('x^7);
    for(k=1,6,
      residual=tracevalue((f-1)/rseries,rseries,f)-target;
      rseries-=polcoef(residual,k,'x)*'x^k/(1+1/seed^2);
    );
    aseries=(f-1)/rseries;
    need(valuation(tracevalue(aseries,rseries,f)-target,'x)>=7,"fixed-trace series");
    monomials=vector(count,i,aseries^((i-1)\2)*rseries^((i-1)%2));
    for(j=1,count,
      order=(j-1)\2;
      value=formvalue(change,j,target,monomials);
      need(valuation(value,'x)>=order,"fixed-fibre order on individual branch");
      evaluations[branch,j]=polcoef(value,order,'x);
    );
  );
  for(k=0,5,
    pair=matrix(2,2,i,j,evaluations[i,2*k+j]);
    need(matdet(pair)!=0,Str("separated leading jets on both branches at t=",target));
  );
}

checkflag() =
{
  my(f='x+O('x^7), rho=Mod('y,'y^2-'z*'y-1), a=(f-1)/rho);
  my(tseries=tracevalue(a,rho,f), count=12, change=matid(count));
  my(monomials=vector(count,i,a^((i-1)\2)*rho^((i-1)%2)));
  my(first, jets, chosen, indices, pivot, weights, vectorjet, detat, den, degree_t=0);
  need(lift(polcoef(tseries,0,'x))=='z,"trace on F=0");
  need(valuation(tseries-'z,'x)==4,"initial change of trace at fixed R");

  \\ A^a R^j, 0<=a<6, 0<=j<2. At each order take two independent
  \\ jets, with determinant a unit at z=0, then kill the other jets.
  for(k=0,5,
    first=2*k+1;
    jets=matrix(2,count-first+1);
    for(j=first,count, jets[,j-first+1]=jet(change,j,k,tseries,monomials));
    chosen=[];
    for(i=1,matsize(jets)[2]-1,
      for(j=i+1,matsize(jets)[2],
        detat=jets[1,i]*jets[2,j]-jets[2,i]*jets[1,j];
        if(subst(detat,'z,0)!=0, chosen=[i,j]; break(2));
      );
    );
    need(#chosen==2,Str("rank two at trace zero, order ",k));
    indices=concat([vector(first-1,i,i),vector(2,i,first-1+chosen[i]),
      select(i->i!=first-1+chosen[1] && i!=first-1+chosen[2],
        vector(count-first+1,i,first+i-1))]);
    change=matrix(count,count,i,j,change[i,indices[j]]);
    pivot=matrix(2,2,i,j,jets[i,chosen[j]]);
    for(j=first+2,count,
      vectorjet=jet(change,j,k,tseries,monomials);
      weights=pivot^-1*vectorjet;
      change[,j]=change[,j]-weights[1]*change[,first]-weights[2]*change[,first+1];
    );
  );

  \\ Clear all coefficient denominators. This retains a basis at trace zero.
  for(j=1,count,
    den=1;
    for(i=1,count, den=lcm(den,denominator(change[i,j])));
    need(subst(den,'z,0)!=0,"regular denominator");
    change[,j]=den*change[,j];
    for(i=1,count,
      need(denominator(change[i,j])==1,"integral polynomial coefficient");
      degree_t=max(degree_t,poldegree(change[i,j],'z));
    );
  );
  my(det=matdet(change));
  need(subst(det,'z,0)!=0 && subst(det,'z,3/2)!=0,"specialized bases");
  for(j=1,count,
    need(valuation(formvalue(change,j,tseries,monomials),'x)==(j-1)\2,
      Str("exact generic F-order for column ",j));
  );
  for(k=0,5,
    pivot=matrix(2,2);
    for(j=1,2,pivot[,j]=jet(change,2*k+j,k,tseries,monomials));
    detat=matdet(pivot);
    need(subst(detat,'z,0)!=0 && subst(detat,'z,3/2)!=0,
      Str("independent successive jets at both traces, order ",k));
  );
  checkfibre(change,0,[1,-1]);
  checkfibre(change,3/2,[2,-1/2]);
  print("12 symbolic forms: F-orders 0,0,1,1,2,2,3,3,4,4,5,5.");
  print("Change of basis and leading-jet pairs invertible on fixed fibres t=0 and t=3/2.");
  print("Maximum trace degree after denominator clearing: ",degree_t,".");
}

stripcounts(u,v) = [25*v+16*u, 300*v+8*u*(u+49), 25*v*(v-1)/2+120*u];

checkcounts() =
{
  my(n='w,u,v,p,d,sa,sr,l,expect,actual,large,small);
  for(which=1,2,
    u=if(which==1,25*n,5*n);
    v=if(which==1,16*n,4*n);
    [d,sa,sr]=stripcounts(u,v);
    l=d*(d-2)/4; \\ d is even in both shapes, sum floor(i/2), 0<=i<d.
    actual=[polcoef(sa,2,n),polcoef(sr,2,n)]/polcoef(l,2,n);
    expect=if(which==1,[1/32,1/50],[2/81,2/81]);
    need(actual==expect,"strip limiting exponent");
    p=4;
    u=subst(u,n,p); v=subst(v,n,p);
    large=concat(vector(25,i,vector(v,j,[i-1,j-1])));
    small=concat(vector(u,i,vector(16,j,[25+i-1,j-1])));
    my(points=concat(large,small), size=#points);
    need(size==#Set(points) && [size,sum(i=1,size,points[i][1]),
      sum(i=1,size,points[i][2])]==stripcounts(u,v),"enumerated strip counts");
    need(sum(i=0,size-1,i\2)==size*(size-2)/4,"F-orders summed");
  );
  for(i=1,3,
    my(h=[6,16,25][i],width=2*n);
    d=h*width; l=d*(d-2)/4; sr=h*width*(width-1)/2;
    need(polcoef(sr,2,n)/polcoef(l,2,n)==2/h,"one unbounded coordinate");
  );
  need(25/800==1/32 && 16/800==1/50 && 1-2/81==79/81,"combined bounds");
  need(1-2/25>16/25 && 1-2/6>16/25,"uniform exponent 1/25");
  print("Exact strip exponents (1/32,1/50), (2/81,2/81), and 2/h for h=6,16,25.");
}

checktrace() =
{
  my(a='x,r='y,t=tracevalue(a,r,1+a*r));
  need(poldegree(t,a)==25 && poldegree(t,r)==16 &&
    polcoef(polcoef(t,25,a),16,r)==1,"trace leading monomial");
  print("Digit-matrix trace has bidegree (25,16) and coefficient 1 at A^25 R^16.");
}

iferr({checktrace(); checkflag(); checkcounts();},e,{print(e); quit(1);});
