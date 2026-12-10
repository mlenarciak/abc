\\ Arithmetic examples for the sparse gcd theorem in Note 49.

check_reciprocals() = {
  my(checked = 0, root, scale, reciprocal, x);
  for(d = 1, 12,
    foreach([8, 227, 483], b,
      x = 29^b;
      for(w = -1, 1,
        root = 13^w * 29^(b \ d);
        scale = 13^(-d*w) * 29^(b % d);
        if(scale * root^d != x || valuation(scale, 13) != -d*w,
          error("incorrect character rescaling"));
        reciprocal = 'z^(2*d) + (13*scale)^2;
        if(!polisirreducible(reciprocal), error("reducible reciprocal"));
        if(root^(2*d) * subst(reciprocal, 'z, 1/root) != 1+169*x^2,
          error("reciprocal evaluation differs from the original row"));
        checked++;
      );
    );
  );
  if(checked != 108, error("missing rescaling cases"));
  print(checked, " rational Eisenstein examples checked with polisirreducible.");
};

check_boundaries() = {
  my(t, x, row, left, right);
  for(n = 1, 20,
    t = 29^n;
    x = t^2;
    row = 1+4*x^2;
    left = 2*t^2-2*t+1;
    right = 2*t^2+2*t+1;
    if(left*right != row || gcd(row, left) != left, error("factor identity"));
    if(!(x < left && left < right && right < 3*x), error("factor sizes"));
  );
  row = 1+169*29^16;
  if(valuation(row, 5) != 2 || gcd(row, 5) != 5 || (row/5) % 5,
    error("ordinary square hit"));
  if(valuation(1+169*29^6, 5) != 4, error("higher-valuation control"));
  print("20 coefficient-two factorizations and both valuation controls passed.");
};

check_sparse_multiples() = {
  my(row, divisor, candidate, tested = 0, above = 0, full_sparse = 0);
  foreach([227, 483, 739], b,
    row = 1+169*29^(2*b);
    if(row != 1+24*29^(2*b)+5*29^(2*b+1), error("three-digit expansion"));
    if(#select(t -> t != 0, digits(row/2, 29)) != 2*b+2,
      error("half-row digit count"));
    for(index = 2, 200,
      if(row % index, next);
      divisor = row/index;
      for(multiplier = 1, index-1,
        if(#select(t -> t != 0, digits(multiplier*divisor, 29)) <= 3,
          error("unexpected earlier sparse multiple"));
        tested++;
      );
      for(multiplier = index, 30*index,
        candidate = multiplier*divisor;
        if(#select(t -> t != 0, digits(candidate, 29)) <= 3,
          if(candidate % row, error("sparse multiple missing the full row"));
          full_sparse++;
        );
        above++;
      );
    );
    if(#select(t -> t != 0, digits(29^b*row, 29)) != 3,
      error("three-digit shifted row"));
  );
  if(!tested || !full_sparse, error("missing sparse multiple controls"));
  print("All ", tested, " proper multiples below the three test rows had more than three digits (indices 2 to 200).");
  print("From each row through 30 times the row: ", above, " divisor multiples tested, ", full_sparse, " sparse hits, all divisible by the full row.");
};

check_two_digit_gaps() = {
  my(pts, bin, u, v, w, L, row, h, d, a, c, rational, ord, checks = [0, 0]);
  for(b = 1, 8, for(k = 1, 12,
    row = 1+169*29^(2*b);
    L = 1+sqrtint(2*b+k);
    pts = Map();
    for(i = 0, L, for(j = 0, L,
      bin = (2*b*i+k*j) \ L;
      if(mapisdefined(pts, bin),
        u = i-mapget(pts, bin)[1]; v = j-mapget(pts, bin)[2]; break(2));
      mapput(pts, bin, [i,j]);
    ));
    w = 2*b*u+k*v;
    if((!u && !v) || max(abs(w), max(abs(u), abs(v))) > L,
      error("lattice collision"));
    for(a0 = 1, 28, for(c0 = 1, 28,
      h = gcd(a0,c0); a = a0/h; c = c0/h;
      d = gcd(row, a0*29^k+c0);
      d /= gcd(d,h);
      if(d <= 2, next);
      if(a == c || a == 13*c || c == 13*a,
        ord = znorder(Mod(29,d));
        if(ord > 4*(b+k), error("order of 29 in a dependent case"));
        checks[1]++,
        rational = (-1/169)^u*(-c/a)^v/29^w;
        if(rational == 1 || (numerator(rational)-denominator(rational)) % d,
          error("independent two-digit congruence"));
        if(d > 2*(169*29*28)^L, error("two-digit bound"));
        checks[2]++;
      );
    ));
  ));
  if(vecmin(checks) <= 0, error("untested two-digit branch"));
  print("Nontrivial two-digit controls: ", checks[1], " dependent and ", checks[2], " independent.");
};

check_reciprocals();
check_boundaries();
check_sparse_multiples();
check_two_digit_gaps();
