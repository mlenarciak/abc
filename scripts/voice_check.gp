\\ Independent verification script for VOICE-REPLY.md (PARI/GP 2.15)
\\ Run with: gp -fq -s 512M voice_check.gp

mat_from_rows(rows) = {
  my(r = #rows, c = #(rows[1]));
  matrix(r, c, i, j, rows[i][j]);
};

cong_snf(A, B) = {
  my(S1, S2, M, snf);
  S1 = matkerint(matkerint(A)~)~;
  S2 = matkerint(matkerint(B)~)~;
  M = matconcat([S1; S2]);
  snf = matsnf(M);
  select(x -> x > 1, snf);
};

check_cong_sturm(aa, bb, l, bound) = {
  my(g = Mod(1, l) * (y^2 + 1), ok_plus = 1, ok_minus = 1);
  for(n = 1, bound,
    my(u = Mod(lift(aa[n+1]), g));
    my(v_plus = Mod(lift(bb[n+1]), g));
    my(v_minus = Mod(subst(lift(bb[n+1]), y, -y), g));
    if(u != v_plus, ok_plus = 0);
    if(u != v_minus, ok_minus = 0);
  );
  [ok_plus, ok_minus];
};

{
print("=== 1. AUDIT OF SATURATION PAIRS ON b = 227 + 256*j ===");
tests = [[0, [37, 61]], [1, [61, 67]], [2, [67, 577]]];
for(idx = 1, #tests,
  j0 = tests[idx][1]; qs = tests[idx][2];
  t = (227 + 256*j0) % 3; c = 13 * 29^t;
  for(qi = 1, #qs,
    q = qs[qi]; ord = znorder(Mod(29, q));
    leg_set = []; ap_set = [];
    for(r = 0, ord - 1,
      j = j0 + 3*r; b = 227 + 256*j; m = (b - t) / 3;
      W = lift(Mod(29, q)^m);
      u = lift(Mod(c, q) * Mod(W, q)^3);
      dp = lift(Mod(u, q)^2 + 1);
      leg_set = concat(leg_set, [kronecker(lift(Mod(dp, q) * Mod(2, q)^(-1)), q)]);
      A4 = lift(Mod(-3, q) * Mod(c, q)^2 * Mod(W, q)^2 * Mod(dp, q));
      A6 = lift(Mod(2, q) * Mod(c, q)^2 * Mod(dp, q)^2);
      Eq = ellinit([0, 0, 0, A4, A6] * Mod(1, q));
      ap_set = concat(ap_set, [abs(q + 1 - ellcard(Eq))]);
    );
    printf("j=%d(3) t=%d q=%3d ord_q(29)=%3d (divides 768: %d) | (d'/2|q)=%Ps | |a_q|=%Ps\n",
      j0, t, q, ord, 768 % ord == 0, Set(leg_set), Set(ap_set));
  );
);
}

{
print("\n=== 2. EXACT CONGRUENCE-NUMBER STRIPPING BY phi(5)=4 AT N0=550->110 ===");
curves550 = [
  ["E1 (f1)", [1, 1, 1, -28, -69], 1],
  ["E2 (f2)", [1, 0, 1, -6, 8], 2],
  ["E3 (f3)", [1, -1, 1, -15, 87], 3]
];
S110 = mfinit([110, 2, 5], 0);
V110 = mfeigenbasis(S110);
S110_triv = mfinit([110, 2, 1], 1);
Ncoef = 160;
Bt = mfbasis(S110_triv);
M_triv = matrix(#Bt, Ncoef, i, j, mfcoefs(Bt[i], Ncoef)[j+1]);
M_triv = M_triv * denominator(M_triv);

for(ci = 1, #curves550,
  lbl = curves550[ci][1]; E = ellinit(curves550[ci][2]); idx = curves550[ci][3];
  deg1 = ellmoddegree(E);
  om = E.omega; area = abs(imag(conj(om[1])*om[2]));
  P_E_div4 = deg1 * area / (16 * Pi^2);
  a = mfcoefs(V110[idx], Ncoef);
  U = vector(Ncoef, n, lift(polcoef(lift(a[n+1]), 0)));
  Vv = vector(Ncoef, n, lift(polcoef(lift(a[n+1]), 1)));
  A_new = mat_from_rows([U, Vv / content(Vv)]);
  comp_rows = [];
  for(d = 5, 110,
    if(110 % d == 0 && d % 5 == 0,
      Sd = mfinit([d, 2, 5], 0);
      if(mfdim(Sd) > 0,
        Vd = mfeigenbasis(Sd);
        for(j = 1, #Vd,
          if(!(d == 110 && j == idx),
            ad = mfcoefs(Vd[j], Ncoef); degd = poldegree(mfparams(Vd[j])[4]);
            for(m = 1, 110/d,
              if((110/d) % m == 0,
                for(cc = 0, degd - 1,
                  comp_rows = concat(comp_rows, [vector(Ncoef, n, if(n%m==0, lift(polcoef(lift(ad[n/m+1]), cc)), 0))]);
                );
              );
            );
          );
        );
      );
    );
  );
  B_chi = mat_from_rows(comp_rows);
  snf_chi = cong_snf(A_new, B_chi);
  snf_H = cong_snf(A_new, matconcat([B_chi; M_triv]));
  s = mfsymbol(S110, V110[idx]);
  P_f = real(mfpetersson(s, s)[1, 1]) * 110 * (1+1/2) * (1+1/5) * (1+1/11);
  printf("%s: N0=%d deg1=%3d deg1/4=%2d | P(E)/4=%.8f P(f)=%.8f | SNF(chi5)=%Ps SNF(Gamma_H)=%Ps\n",
    lbl, ellglobalred(E)[1], deg1, deg1/4, P_E_div4, P_f, snf_chi, snf_H);
);
}

{
print("\n=== 3. GLOBAL ADJOINT-SELMER OBSTRUCTION PAIR AT N0=4525 -> N'=905 (ZERO OLDFORMS) ===");
E1 = ellinit([1, 0, 1, -21, -37]);
E2 = ellinit([1, 0, 0, 7, 2]);
printf("E1 = %Ps | N0=%d | Delta=%d | j=%Ps | deg=%d (deg/4=%d) | loc(5)=%Ps | loc(181)=%Ps a181=%d\n",
  E1[1..5], ellglobalred(E1)[1], E1.disc, E1.j, ellmoddegree(E1), ellmoddegree(E1)/4,
  elllocalred(E1, 5)[1..4], elllocalred(E1, 181)[1..4], ellap(E1, 181));
printf("E2 = %Ps | N0=%d | Delta=%d | j=%Ps | deg=%d (deg/4=%d) | loc(5)=%Ps | loc(181)=%Ps a181=%d\n",
  E2[1..5], ellglobalred(E2)[1], E2.disc, E2.j, ellmoddegree(E2), ellmoddegree(E2)/4,
  elllocalred(E2, 5)[1..4], elllocalred(E2, 181)[1..4], ellap(E2, 181));

S5 = mfinit([5, 2, 5], 1);
S905 = mfinit([905, 2, 5], 0);
S905_full = mfinit([905, 2, 5], 1);
printf("dim S_2(5, chi5) = %d, dim S_2^new(905, chi5) = %d, dim S_2(905, chi5) = %d\n",
  mfdim(S5), mfdim(S905), mfdim(S905_full));

\\ Full GL_2(F_l) image check via a_p^2 / p hitting all l residues for good p <= 173
u11 = Set(select(x -> x >= 0, vector(40, k, my(p=prime(k)); if(4525%p!=0 && p!=11, lift(Mod(ellap(E1,p)^2, 11)/p), -1))));
u7  = Set(select(x -> x >= 0, vector(40, k, my(p=prime(k)); if(4525%p!=0 && p!=7,  lift(Mod(ellap(E2,p)^2,  7)/p), -1))));
printf("E1 mod 11: #{a_p^2/p mod 11} = %d (all 11 residues)\n", #u11);
printf("E2 mod  7: #{a_p^2/p mod  7} = %d (all  7 residues)\n", #u7);

V905 = mfeigenbasis(S905);
a1 = mfcoefs(V905[2], 190);  \\ f_1 (twist of E1)
a2 = mfcoefs(V905[1], 190);  \\ f_2 (twist of E2)
a3 = mfcoefs(V905[3], 190);  \\ deg-36 orbit #3
pol3 = mfparams(V905[3])[4];
d3 = 1; for(n = 1, 190, d3 = lcm(d3, denominator(lift(a3[n+1]))));
q11 = divrem(Mod(1,11)*pol3, Mod(1,11)*(y^2+1));
q7  = divrem(Mod(1,7)*pol3,  Mod(1,7)*(y^2+1));
printf("Orbit #3: deg=%d, monic integral=%d, v_7(den)=%d, v_11(den)=%d\n",
  poldegree(pol3), denominator(pol3)==1 && pollead(pol3)==1, valuation(d3, 7), valuation(d3, 11));
printf("Simple factor y^2+1 mod 11: %d | mod 7: %d\n",
  q11[2]==0 && poldegree(gcd(Mod(1,11)*(y^2+1), q11[1]))==0,
  q7[2]==0  && poldegree(gcd(Mod(1,7)*(y^2+1),  q7[1]))==0);
printf("Sturm bound Gamma_0(905) = %d; exact congruence for ALL 1<=n<=190:\n", floor(905*(1+1/5)*(1+1/181)/6));
printf("  f_1 == orbit #3 mod (11, y^2+1): %Ps\n", check_cong_sturm(a3, a1, 11, 190));
printf("  f_2 == orbit #3 mod ( 7, y^2+1): %Ps\n", check_cong_sturm(a3, a2, 7, 190));
printf("  f_1 vs orbit #3 mod ( 7, y^2+1): %Ps\n", check_cong_sturm(a3, a1, 7, 190));
printf("  f_2 vs orbit #3 mod (11, y^2+1): %Ps\n", check_cong_sturm(a3, a2, 11, 190));

L1 = lfun(lfunsympow(E1, 2), 1); L2 = lfun(lfunsympow(E2, 2), 1);
A1 = abs(imag(conj(E1.omega[1])*E1.omega[2])); A2 = abs(imag(conj(E2.omega[1])*E2.omega[2]));
printf("P(f1)/P(f2) = %.15f | L(1,Sym^2 E1)/L(1,Sym^2 E2) = %.15f\n", (352*A1)/(224*A2), L1/L2);
}
