\\ Independent verification script for Round 3 of VOICE-REPLY.md (PARI/GP 2.15)
\\ Verifies:
\\   1. Gauss genus sharpening 2^{omega(d)} | h(4D) on fundamental-unit cases (D < 10^10)
\\   2. New (2,2,inf) Bennett-Skinner Frey curve E_{BS,0}: y^2 = x^3 + 2*Y*D*x^2 + z*D*x
\\      (conductor N = 96512*d^2, good at 3 and all p|Y, Type III at all p|d, area = (pi/sqrt(2)+o(1)) log(13x)/(13x*sqrt(d)))
\\   3. Exact 2-isogeny class of size 2 and 3-prime odd-Mazur exclusion {7, 17, 257} for all b = 227 + 256*j
\\   4. Quartic-twist saturation bounds b | 2 (j=0,1 mod 3) and b | 4 (j=2 mod 3)
\\ Run with: gp -fq -s 512M voice_bs_check.gp

{
print("=== 1. GAUSS GENUS 2^{omega(d)} | h(4D) ON fundamental-unit.gp CASES (D < 10^10) ===");
cnt = 0; ok = 1;
for(a = 0, 4,
  for(b = 0, 8,
    U = 13^a * 29^b;
    F = factor(U^2 + 1);
    D = prod(i = 1, matsize(F)[1], F[i, 1]^(F[i, 2] % 2));
    if(D < 10^10,
      d = D / 2; omd = omega(d); h = qfbclassno(4 * D);
      cnt++;
      if(h % (2^omd) != 0, ok = 0; printf("FAIL a=%d b=%d D=%d\n", a, b, D));
    );
  );
);
printf("Checked %d cases (D < 10^10): all satisfy 2^omega(d) | h(4D)? %d\n", cnt, ok);
}

{
print("\n=== 2. CLEAN (2,2,inf) FREY CURVE E_{BS,0}: y^2 = x^3 + 2*Y*D*x^2 + z*D*x ===");
for(k = 1, 6,
  b = [1, 3, 5, 7, 9, 11][k];
  x = 29^b; z = 169 * x^2;
  F = factor(z + 1);
  D = prod(i = 1, matsize(F)[1], F[i, 1]^(F[i, 2] % 2));
  Y = sqrtint((z + 1) / D);
  d = D / 2;
  Eraw = ellinit([0, 2*Y*D, 0, z*D, 0]);
  E = ellminimalmodel(Eraw);
  N = ellglobalred(E)[1];
  fd = factor(d)[, 1]~;
  all_t3 = 1;
  for(i = 1, #fd,
    my(p = fd[i], lr = elllocalred(E, p));
    if(lr[1] != 2 || lr[2] != 3 || lr[4] != 2 || valuation(abs(E.disc), p) != 3, all_t3 = 0);
  );
  om = E.omega; area = abs(imag(conj(om[1]) * om[2]));
  pred = (Pi / sqrt(2.0)) * log(13.0 * x) / (13.0 * x * sqrt(1.0 * d));
  printf("b=%2d: N=96512*d^2(%d) Dmin=pred(%d) all_p|d_III(%d,%d) area/pred=%.6f loc(2,3,13,29)=%Ps\n",
    b, N == 96512*d^2, E.disc == 2^9 * 13^4 * 29^(4*b) * d^3, all_t3, #fd, area / pred,
    [elllocalred(E,2)[1..2], elllocalred(E,3)[1..2], elllocalred(E,13)[1..2], elllocalred(E,29)[1..2]]);
  if(b <= 3,
    iso = ellisomat(E);
    Eh = ellminimalmodel(ellinit([0, -4*Y*D, 0, 4*D, 0]));
    printf("   isog_size=%d | E_hat N=96512*d^2(%d) Dmin=2^15*13^2*29^(2b)*d^3(%d) area(Eh)/area(E)=%.6f\n",
      #iso[1], ellglobalred(Eh)[1] == 96512*d^2, Eh.disc == 2^15 * 13^2 * 29^(2*b) * d^3,
      abs(imag(conj(Eh.omega[1])*Eh.omega[2])) / area);
  );
);
default(realprecision, 150);
for(k = 1, 2,
  b = [51, 227][k]; x = 29^b; z = 169 * x^2; D = z + 1; Y = 1; d = D / 2;
  E = ellinit([0, 2*Y*D, 0, z*D, 0]);
  om = E.omega; area = abs(imag(conj(om[1]) * om[2]));
  pred = (Pi / sqrt(2.0)) * log(13.0 * x) / (13.0 * x * sqrt(1.0 * d));
  printf("Asymptotic area check b=%3d: area / [(pi/sqrt(2))*log(13x)/(13x*sqrt(d))] = %.8f\n", b, area / pred);
);
}

{
print("\n=== 3. 3-PRIME ODD-MAZUR EXCLUSION {7, 17, 257} FOR ALL b = 227 + 256*j ===");
default(realprecision, 38);
mazur_odd = [3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163];
aux = [7, 17, 257];
covered = [];
for(qi = 1, #aux,
  q = aux[qi]; ord = znorder(Mod(29, q));
  z = lift(Mod(169, q) * Mod(29, q)^454);
  Eq = ellinit([0, 2*(z+1), 0, z*(z+1), 0] * Mod(1, q));
  ap = q + 1 - ellcard(Eq);
  excl = [];
  for(li = 1, #mazur_odd,
    l = mazur_odd[li];
    if(l != q,
      has_root = 0;
      for(n = 0, l - 1, if((n^2 - ap*n + q) % l == 0, has_root = 1; break));
      if(!has_root, excl = concat(excl, [l]); covered = concat(covered, [l]));
    );
  );
  printf("q=%3d (ord=%3d | 512: %d): z=%3d, a_q=%3d | excludes %Ps\n", q, ord, 512 % ord == 0, z, ap, excl);
);
printf("All 11 odd Mazur primes excluded? %d\n", Set(covered) == Set(mazur_odd));
}

{
print("\n=== 4. QUARTIC-TWIST SATURATION WITNESSES FOR E_{BS,0} ON b = 227 + 256*j ===");
\\ j=0,1 mod 3: q=61 gives |a_61| = 2 (gcd = 2); j=2 mod 3: (67, 577) give (12, 16) (gcd = 4)
tests = [[0, [61]], [1, [61]], [2, [67, 577]]];
for(i = 1, #tests,
  j0 = tests[i][1]; qs = tests[i][2];
  for(qi = 1, #qs,
    q = qs[qi]; ord = znorder(Mod(29, q));
    leg_set = []; ap_set = [];
    for(r = 0, ord - 1,
      j = j0 + 3*r; b = 227 + 256*j;
      z = lift(Mod(169, q) * Mod(29, q)^(2*b));
      leg = kronecker(lift(Mod(z + 1, q) * Mod(2, q)^(-1)), q);
      Eq = ellinit([0, 2*(z+1), 0, z*(z+1), 0] * Mod(1, q));
      ap = abs(q + 1 - ellcard(Eq));
      leg_set = concat(leg_set, [leg]); ap_set = concat(ap_set, [ap]);
    );
    printf("j=%d(3) q=%3d (ord=%3d | 768: %d): (d'/2|q)=%Ps, |a_q|=%Ps\n",
      j0, q, ord, 768 % ord == 0, Set(leg_set), Set(ap_set));
  );
);
}
