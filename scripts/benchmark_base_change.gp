\\ Quadratic base change on the two b=1 benchmark witnesses.
check_base_change(K, d, z, seed, t, u, limit) = {
  my(nbase = 96512*d^2, disc = 8*t*abs(seed));
  my(base = ellinit([0,4*d^2,0,2*d^3*z^2,0]));
  my(neg = elltwist(base,seed*u), pos = elltwist(base,8*t*u));
  my(over_field = ellinit(neg[1..5],K));
  my(rel = idealnorm(K,ellglobalred(over_field)[1]));
  my(nneg = ellglobalred(neg)[1], npos = ellglobalred(pos)[1]);
  if(K.disc != -disc || rel != (nbase*u^2/8)^2, error("relative conductor"));
  if(nneg*npos != disc^2*rel || nneg*npos != (nbase*(disc/8)*u^2)^2, error("absolute conductor"));
  my(neg_coeff = ellan(neg,limit), pos_coeff = ellan(pos,limit));
  my(ideal_count = vector(limit,n,sumdiv(n,j,kronecker(K.disc,j))));
  my(inert = 0);
  for(n = 1, limit,
    my(coeff = sumdiv(n,j,neg_coeff[j]*pos_coeff[n/j]));
    my(majorant = sumdiv(n,j,ideal_count[j]*ideal_count[n/j]));
    if(coeff^2 > n*majorant^2, error(Str("coefficient bound at ",n)));
  );
  forprime(p = 3, 97,
    if(gcd(p,nbase*disc*u) == 1 && kronecker(K.disc,p) == -1,
      my(a = ellap(base,p), an = ellap(neg,p), ap = ellap(pos,p));
      my(ak = ellap(over_field,idealprimedec(K,p)[1]));
      if(an+ap != 0 || an*ap != -a^2 || ak != a^2-2*p, error("inert trace"));
      inert++;
    );
  );
  print("u=",u,", relative conductor norm ",rel,", ",inert," inert traces, coefficients 1..",limit," verified.");
};

{
my(d = 71065, z = 377, seed = -47, t = 103, K = nfinit(x^2-2*t*seed));
foreach([1,257,373*1637,373*3389],u,check_base_change(K,d,z,seed,t,u,4096));
print("PASS");
}
