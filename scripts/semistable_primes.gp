check(b, expectedN, expectedDegree, coefficients, witnesses)={
  my(E=ellinit([0,0,1,-1,b]), R=ellglobalred(E), N=R[1], bad=factor(N)[,1]);
  if(N!=expectedN || abs(E.disc)!=N || !issquarefree(N),error("conductor"));
  if(#ellisomat(E,,1)[1]!=1 || ellmoddegree(E)!=expectedDegree,error("degree or isogeny class"));
  for(i=1,#bad,if(elllocalred(E,bad[i])[2]!=5 || elllocalred(E,bad[i])[4]!=1,error("I1")));
  for(i=2,3,if(!polisirreducible(elldivpol(E,i)),error("division polynomial")));
  print([b,N,bad~,expectedDegree,factor(expectedDegree)~]);
  for(i=1,#coefficients,my(l=coefficients[i],q=witnesses[i],a=ellap(E,q));
    if(!isprime(l) || expectedDegree%l || kronecker(a^2-4*q,l)!=-1,error("residual witness"));
    print([l,q,a,vector(#bad,j,gcd(l,bad[j]^2-1))]));
}
check(-8,25883,5736,[239,3],[2,2])
if(!isprime(93923) || gcd(797,93923*(93923^2-1))!=1,error("prime conductor and neighbors"));
check(-15,93923,35865,[797],[3])
