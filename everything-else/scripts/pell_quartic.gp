\\ Independent PARI/GP field-isomorphism checks for Note 83.
simplest(t) = x^4-t*x^3-6*x^2+t*x+1;
cofactorfield(u,g) = {
  my(m=(u^2+1)/g^2);
  if(type(m)!="t_INT",error("non-integral cofactor"));
  x^4-4*g*m*x^2+4*m
};
checkiso(u,g,t,want) = {
  my(P=cofactorfield(u,g), Q=simplest(t), iso);
  if(!polisirreducible(P) || !polisirreducible(Q), error("reducible control"));
  iso=nfisisom(P,Q);
  if((iso!=0)!=want,error("field discrepancy ",[u,g,t,want,iso]));
  if(want,
     if(#iso!=4,error("expected four embeddings"));
     for(j=1,#iso,if(subst(P,x,Mod(iso[j],Q))!=0,error("bad embedding")))
  );
  print("U = ",u,", g = ",g,", T = ",t,", isomorphic = ",want)
};
runchecks() = {
  my(u=13*29^3, E, disc1, disc2, p=3229937);
  if(simplest(0)!=(x^2-2*x-1)*(x^2+2*x-1),error("T = 0"));
  if(simplest(3)!=(x^2-4*x-1)*(x^2+x-1),error("T = 3"));
  if(simplest(-3)!=(x^2+4*x-1)*(x^2-x-1),error("T = -3"));
  if(!isprime(80420113),error("d factor"));
  E=quadunit(4*2*80420113);
  if(component(E,2)!=u || component(E,3)!=25,error("wrong supported unit"));
  checkiso(u,25,4*u,1);
  checkiso(u,25,-4*u,1);
  checkiso(u,5,4*u,0);
  checkiso(43,5,4*43,0);
  E=quadunit(4*74);
  if(component(E,2)!=43 || component(E,3)!=5,error("wrong small unit"));
  E=E^5;
  if(component(E,3)!=5^2*461*23741,error("small witness failure"));
  checkiso(43,5,4*component(E,2),0);
  disc1=nfdisc(cofactorfield(43,5));
  disc2=nfdisc(simplest(4*component(E,2)));
  if(disc2!=disc1*(461*23741)^2,error("unexpected extra discriminant"));
  print("Discriminant ratio at U = 43, n = 5 is (461 * 23741)^2");
  u=13*266705269;
  E=quadunit(4*1152290);
  if(component(E,2)!=u || component(E,3)!=p,error("wrong planted unit"));
  checkiso(u,p,4*u,0);
  checkiso(13*679,677,52,1);
  checkiso(13*679,677,4*13*679,0);
  checkiso(1,1,956,1);
  print("All field comparisons passed")
};
iferr(runchecks(),E,print(E);quit(1));
