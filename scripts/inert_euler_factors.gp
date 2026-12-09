\\ Run with gp -q -f scripts/inert_euler_factors.gp.
check(test, label) = if(!test, error(label));

{
  my(X = 'X, linear, first_ratio, scaled_ratio, cubic_ratio, remainder);
  forstep(weight = 2, 4, 2,
    linear = 1 + weight*X;
    first_ratio = ((1+X)/(1-X))^(weight/2);
    scaled_ratio = subst(first_ratio, X, X^2);
    cubic_ratio = subst(first_ratio, X, X^3);
    remainder = linear / (first_ratio * scaled_ratio^(-weight/2));
    check(valuation(remainder-1, X) == 3, "second-order Euler factor");
    remainder /= cubic_ratio^((weight^2-1)/3);
    check(valuation(remainder-1, X) >= 4, "third-order Euler factor");
  );
  check((1+X)^2 == (1+X)/(1-X)*(1-X^2), "squarefree factor");
  check((1-X)^2 == (1-X^2)/((1+X)/(1-X)), "dyadic recursion");
}

inert_weight(n, d, excluded, squarefree_only) = {
  my(factors = factor(n)[,1]);
  if(gcd(n, excluded) != 1 || (squarefree_only && !issquarefree(n)), return(0));
  for(i = 1, #factors, if(kronecker(8*d,factors[i]) != -1, return(0)));
  2^#factors;
};

{
  my(d = 71065, bound = 2048, n0 = 7, excluded = 754*d*n0, psiD = coredisc(-4*13*(-n0)));
  my(num = vector(bound, n, if(gcd(n,excluded)==1, kronecker(psiD,n), 0)));
  my(den = vector(bound, n, num[n]*kronecker(8*d,n)));
  my(coeffs = dirdiv(num,den));
  check(coeffs == vector(bound,n,inert_weight(n,d,excluded,0)*num[n]), "Dirichlet quotient coefficients");
  for(n = 1, bound,
    if(inert_weight(n,d,excluded,0),
      my(kernel = core(n));
      for(i = 1, 3,
        my(ch = [-4,13,29][i]);
        check(kronecker(ch, n) == kronecker(ch, kernel), "kernel projection");
      );
    );
  );
  for(e = 0, 1, for(j = 1, 4, for(k = 1, 5,
    my(n = [1,3,5,13,5*13*29][k], eta = (-4)^e * [1,13,29,377][j]);
    my(psi = coredisc(eta * (-1)^((n-1)/2) * n));
    my(twisted = coredisc(8*d*psi));
    check(abs(twisted/psi) == 8*d/(4^e*gcd(d,n)^2), "primitive conductor ratio");
  )));
}

{
  my(base = ellinit([0,0,0,4,0]), k = 521, h = 17, u = k*h^2, d = 71065);
  my(ms, sym, genuine, imprimitive, local_factor, numerical);
  check(inert_weight(u,d,754*d,0) == 4 && inert_weight(u,d,754*d,1) == 0, "inert support with a square factor");
  check(k%4 == 1 && kronecker(k,13) == 1 && kronecker(k,29) == 1, "common sign projection");
  [ms,sym] = msfromell(base,1);
  genuine = sum(a=1,k,kronecker(k,a)*mseval(ms,sym,[oo,a/k]));
  \\ Averaging translations by j/h selects Fourier indices divisible by h.
  imprimitive = genuine - sum(a=1,k,kronecker(k,a)*sum(j=0,h-1,mseval(ms,sym,[oo,a/k+j/h])))/h;
  local_factor = 1 - ellap(base,h)*kronecker(k,h)/h + 1/h;
  check([genuine,imprimitive,local_factor] == [16,320/17,20/17], "exact imprimitive modular symbol");
  check(imprimitive == genuine*local_factor, "deleted good-prime Euler factor");
  numerical = lfun(elltwist(base,k),1)*sqrt(k)/base.omega[1];
  check(abs(numerical-genuine) < 10^-20, "independent central value");
}
print("PASS inert Euler factors, 2048 quotient coefficients, 40 primitive conductors, and modular symbols 16, 320/17");
