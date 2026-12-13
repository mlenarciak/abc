\\ Independent checks for all coprime pairs. Run where all-32768.csv exists.
\\ Enumerate the first 1024 rows from scratch with PARI's squarefree decomposition.
default(factor_proven, 1);
check(ok, msg) = if(!ok,error(msg));
rrad(n) = {my(f=factor(n));prod(i=1,matsize(f)[1],f[i,1])};
test(r,s) = {
  my(F=r^4+s^4, D=core(F), h=sqrtint(F/D), J=rrad(r*s*(r-s)*(r+s)));
  check(F==D*h^2&&issquarefree(D),"core");
  my(w=J^2*D, left=w^8);
  check(left!=r^63,"unexpected equality");
  if(left<r^63, [r,s,J,D,h], [])
};
verify(B, file) = {
  my(tab=readstr(file), idx=1, count=0);
  for(r=2,B,
    for(s=1,r-1,
      if(gcd(r,s)>1,next);
      count++;
      my(hit=test(r,s));
      if(#hit,
        my(row=apply(x->fromdigits(apply(n->n-48,Vec(Vecsmall(x)))), strsplit(tab[idx],",")));
        check(hit==row,"short mismatch");
        idx++
      )
    )
  );
  for(i=1,#tab,
    my(row=apply(x->fromdigits(apply(n->n-48,Vec(Vecsmall(x)))), strsplit(tab[i],",")));
    my(r=row[1],s=row[2]);
    check((r<=B)==(i<idx),"extra short row");
    check(s>0&&s<r&&r<=32768&&gcd(r,s)==1,"support");
    check(test(r,s)==row,"entry mismatch")
  );
  print("Short pairs ", count, ", short hits ",idx-1,", full hit rows checked ",#tab)
};
iferr(verify(1024,"all-32768.csv"), E,print(E);quit(1));
quit(0);
