\\ Reproduce the finite squarefree list and check the signed tripling map.
\\ Run with gp -q -f. No factor is accepted on a probable-prime test.
default(factor_proven, 1);
issf(n) = {
  my(F = factor(n));
  if(factorback(F) != n, error("factorization"));
  for (i = 1, matsize(F)[1],
    if(!isprime(F[i,1]), error("composite factor"));
    if(F[i,2] > 1, return(0)));
  return(1);
}

\\ m=1, n=floor(2^j/3). Exactly one of 2+3n, 1+3n is 2^j.
family() = {
  my(J = List(), n, e);
  for (j = 2, 90,
    n = 2^j \ 3;
    e = 2 + 3*n == 2^j;
    if(!e && 1 + 3*n != 2^j, error("power of two"));
    if(issf(n) && issf(n+1) && issf(2*n+1) && issf(2+3*n-e), listput(J,j)));
  print("Qualifying exponents in [2,90]: ", #J);
  print(Vec(J));
}

\\ For every positive alpha,beta here, check the exact signed point,
\\ before division by the gcd and passage to absolute values.
triples(a,b,x,y,z) = {
  my(M=a*x^2+b*y^2, D=a*x^4+b*y^4, P,Q,R,T, E, U,V, U3,V3);
  P=D^2+4*b*y^4*M*z^2;
  Q=D^2-4*a*x^4*M*z^2;
  R=D^2-4*x^2*y^2*M^2;
  T=D^2+4*a*b*x^2*y^2*z^4;
  E=ellinit([0,(b-a)*M,0,-a*b*M^2,0]);
  U=a*M*x^2/y^2; V=a*M^2*x*z/y^3;
  U3=U*(P/Q)^2; V3=-V*P*R*T/Q^3;
  if(!ellisoncurve(E,[U,V]) || ellmul(E,[U,V],3)!=[U3,V3], error("tripling"));
  if(U3-a*M != (U-a*M)*(R/Q)^2 || U3+b*M != (U+b*M)*(T/Q)^2, error("roots"));
}
checkpoints() = {
  my(x,y,z,c=0);
  for(m=2,22, for(n=1,m-1,
    if(gcd(m,n)>1 || (m-n)%2==0, next);
    x=m^2+n^2; y=m^2-n^2; z=2*m*n;
    if(y%3, [y,z]=[z,y]);
    for(a=1,5, if(a==3,next); for(b=1,5, triples(a,b,x,y,z); c++))));
  print("Signed tripling on the elliptic quotient: ",c," exact checks");
}
iferr(family();checkpoints(),err,print(err);quit(1));
quit(0);
