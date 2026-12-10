\\ Local reduction and quadratic ideal classes used by the two-twist comparison.
{
  my(D=3085349, A=ellinit([0,-7,0,6,0]), B=ellminimalmodel(elltwist(A,D)));
  my(primes=[2,3,5,D], curves=[A,B], tamagawa=[[2,2,2,1],[2,2,2,4]]);
  if(!isprime(D),error("ratio discriminant"));
  for(i=1,2,
    my(E=curves[i], data=vector(4,j,elllocalred(E,primes[j])[4]));
    if(data!=tamagawa[i] || ellap(E,5)!=1 || valuation(E.disc,5)!=2,
      error("split multiplicative reduction"));
    my(N=ellglobalred(E)[1]);
    for(j=1,#primes,while(N%primes[j]==0,N=N/primes[j]));
    if(N!=1,error("unaccounted conductor prime"))
  );
  my(K=bnfinit(x^2-x+(1-D)/4,1), P=idealprimedec(K,5));
  if(K.cyc!=[3,3] || bnfcertify(K)!=1,error("ratio class group"));
  my(u=bnfisprincipal(K,P[1],0), v=bnfisprincipal(K,P[2],0));
  if(#P!=2 || (u[1]%3==0 && u[2]%3==0) || (u[1]+v[1])%3 || (u[2]+v[2])%3,
    error("split classes at 5"));
  if(kronecker(D,2)!=-1 || kronecker(D,3)!=-1,error("inert primes"));
  for(i=1,2,
    my(t=[907,2339][i], E=ellinit([0,0,0,-t^2,0]));
    if(vector(2,j,elllocalred(E,[2,t][j])[4])!=[2,4],error("CM Tamagawa numbers"));
    my(R=vector(2,j,2*qfrep(matdiagonal([1,2,[32,8][j]]),t,0)[t]));
    if(R!=[[36,36],[132,228]][i] || R[1]-R[2]/2!=18,error("ternary forms"))
  );
  my(L=bnfinit(x^2-x-530368,1), P2=idealprimedec(L,2));
  if(L.disc!=907*2339 || #L.cyc || bnfcertify(L)!=1 || #P2!=2,error("CM ratio field"));
  my(a=bnfisprincipal(L,P2[1],3)[2]);
  if(abs(nfeltnorm(L,a))!=2 || vector(2,i,idealval(L,a,P2[i]))!=[1,0],
    error("correction at 2"));
  print("Tamagawa, split inertia, both certified class groups, and both Tunnell counts passed.")
}
