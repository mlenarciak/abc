\\ Run with gp -fq scripts/cm_odd_torsion.gp
check(ok, label) = if(!ok, print("FAIL ", label); quit(1));

check_prime(p, f, base_disc, quartic_disc, aux, expected_degrees) = {
  my(quartic = polredbest(subst(f, y, x)), g, disc, nf, pr, degrees);
  my(twists = [1, 17, 41, 2, p, 2*p], expected_disc, compositum_degree);
  check(polisirreducible(quartic) && poldegree(quartic) == 4, "quartic degree");
  check(nfdisc(quartic) == quartic_disc, "quartic discriminant");
  for(k = 1, #twists,
    my(d = twists[k]);
    g = polredbest(polresultant(f, x^2 - d*(y^3-y), y));
    check(polisirreducible(g) && poldegree(g) == 8, "point field degree");
    check(nfisincl(quartic, g, 1) != 0, "x-coordinate field inclusion");
    disc = abs(nfdisc(g));
    expected_disc = base_disc;
    if(d % 2 == 0, expected_disc *= 4);
    if(p == 5 && d % p == 0, expected_disc *= p^2);
    if(d == 17 || d == 41, expected_disc *= d^4);
    check(disc == expected_disc, Str("point field discriminant at ", [p,d]));
    if(d == 1,
      compositum_degree = poldegree(polcompositum(g, x^2+1)[1]);
      check(compositum_degree == if(p == 3, 16, 8), "Gaussian compositum degree")
    );
    if(d == 1 || d == 17,
      check(kronecker(d,aux) == if(d == 1, 1, -1), "twist sign");
      nf = nfinit(g);
      pr = idealprimedec(nf, aux);
      check(vecmax(vector(#pr, j, pr[j].e)) == 1, "unramified auxiliary prime");
      degrees = vecsort(vector(#pr, j, pr[j].f));
      check(degrees == expected_degrees, "auxiliary prime residue degrees")
    )
  );
  print("p=", p, " passed for d=", twists);
};

E = ellinit([0, 0, 0, -1, 0]);
check([ellap(E,17), ellap(E,37)] == [2,-2], "Cartan Frobenius traces");
check_prime(3, 3*y^4-6*y^2-1, 2^16*3^7, -1728, 11, [1,1,2,2,2]);
check_prime(5, 5*y^4-2*y^2+1, 2^16*5^3, 320, 29, [1,1,1,1,2,2]);
\\ Small b=1 non-CM sibling of the benchmark progression, using Note 9.
check_benchmark() = {
  my(z = 13*29, d = core(z^2+1)/2, h = sqrtint((z^2+1)/(2*d)));
  my(a = 4*h*d^2, c = 2*d^3*z^2, curve = ellinit([0,a,0,c,0]));
  my(f = elldivpol(curve,3,y), g);
  check(polisirreducible(f) && poldegree(f)==4, "benchmark x-field degree");
  check(abs(nfdisc(f))==2^6*3*(13*29*d)^2, "benchmark x-field discriminant");
  foreach([1,17], m,
    g = polresultant(f, x^2-m*(y^3+a*y^2+c*y), y);
    check(polisirreducible(g) && poldegree(g)==8, "benchmark point degree");
    check(abs(nfdisc(g))==2^22*3^3*(13*29)^4*d^6*m^4, "benchmark point discriminant")
  );
  print("non-CM sibling passed for b=1 and m=1,17");
};
check_benchmark();
print("PASS");
