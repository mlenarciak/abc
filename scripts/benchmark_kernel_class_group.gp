\\ The prime above 11 in the quadratic field of the unknown kernel at 483.
\\ See proof 70 and Mulder, Lemma 3.6 and Proposition A.2.
leading_after_lift(n, exponent, ell) = {
  my(D = -4*n, k = 1+logint(sqrtint(n), 3), r = 3^k);
  if(gcd(n,3) != 1 || kronecker(D,ell) != 1, error("invalid class group inputs"));
  my(g = Vec(qfbred(qfbnupow(qfbprimeform(D,ell), exponent))));
  \\ Replace x,y by x,tx+y to make the leading coefficient a unit at 3.
  my(t = 0);
  while(t < 3 && (g[1]+g[2]*t+g[3]*t^2)%3 == 0, t++);
  if(t == 3, error("failed to find a unit coefficient"));
  my(A = g[1]+g[2]*t+g[3]*t^2, B = g[2]+2*g[3]*t, C = g[3]);
  my(lift = qfbred(Qfb(A,r*B,r^2*C)));
  my(kernel_order_multiple = (r/3)*(3-kronecker(D,3)));
  my(f = Vec(qfbred(qfbnupow(lift,kernel_order_multiple))));
  if(f[2]^2-4*f[1]*f[3] != r^2*D || gcd(gcd(f[1],f[2]),f[3]) != 1, error("invalid lifted form"));
  return(f[1]);
}

smooth_exponent(limit, bound) = {
  my(e = 1);
  forprime(l=2,bound, e *= l^logint(limit,l));
  return(e);
}

control() = {
  my(n = 269*1009^2, h = qfbclassno(-4*269));
  if(h != 22 || leading_after_lift(n,h,5) != 1009^2, error("known square missed"));
  if(issquare(leading_after_lift(n,1,5)), error("known nonsquare missed"));
  print("Control d=269, h=22: the lifted leading coefficient equals 1009^2.");
}

benchmark() = {
  my(numerator = 169*29^966+1, denominator = 50*6358997);
  if(numerator%denominator, error("inexact benchmark cofactor"));
  my(Q = numerator/denominator, bound = 1021);
  if(Q%8 != 5 || Q%11 == 0 || kronecker(-4*Q,11) != 1, error("invalid benchmark inputs"));
  my(e = smooth_exponent(4*Q,bound), A = leading_after_lift(Q,e,11));
  if(logint(e,2)+1 != 803254 || A%37 != 6 || kronecker(6,37) != -1, error("class-order witness failed"));
  print("483: r=3^",1+logint(sqrtint(Q),3),", exponent bits=",logint(e,2)+1,", leading coefficient = 6 mod 37.");
  print("The projected prime-ideal class above 11 has order divisible by a prime > 1021.");
}

control()
benchmark()
