\\ Orders of 2+sqrt(3) at the prime divisors of three original residuals.
\\ Set ABC_739_EXTENDED_TRIAL=1 to also trial-divide the 2161-digit residual through 10^10.
check_torus(ok, message) = if(!ok, error(message));

pell_trace(exponent, modulus) = {
  my(field_polynomial = Mod(1,modulus) * (x^2-4*x+1));
  my(unit = Mod(Mod(1,modulus)*x, field_polynomial));
  my(value = lift(unit^exponent));
  return(lift(4*polcoef(value,1) + 2*polcoef(value,0)));
};

{
  my(bound=100000, smooth=1000, base_exponent=1);
  my(rows=[227,483,739], known=[2434270510565,158974925,305]);
  my(expected_bits=[506412,926680,1347721]);
  my(control=6358997, torus_order=3179499, rational_order=227107);
  my(models=[155808171171786931145109540282896450945779713325205691397171749197957,
             174662413653082062566040671972259024710214813467543625134408778266213]);
  forprime(q=2,bound, base_exponent *= q^logint(bound,q));
  check_torus(gcd(5*13,pell_trace(3,5*13)-2)==5,"mixed-order positive control");
  check_torus(isprime(control) && kronecker(3,control)==-1 && isprime(1059833),"483 control data");
  check_torus(torus_order==3*1059833 && (pell_trace(torus_order,control)-2)%control==0
    && (pell_trace(3,control)-2)%control!=0 && (pell_trace(1059833,control)-2)%control!=0,
    "483 torus order");
  check_torus(znorder(Mod(29,control))==rational_order && gcd(torus_order,rational_order)==1
    && torus_order*rational_order==722086479393,"483 mixed order");
  forprime(q=5,101,
    check_torus((pell_trace(q-kronecker(3,q),q)-2)%q==0,"split/inert torus order");
  );
  for(j=1,#rows,
    my(b=rows[j], K=(169*29^(2*b)+1)/2, R=K/known[j], T=base_exponent);
    check_torus(type(R)=="t_INT" && R%12==5 && kronecker(3,R)==-1,"inert-prime witness");
    forprime(q=2,smooth,T *= q^(logint(R+1,q)-logint(bound,q)));
    my(bits=logint(T,2)+1, common=gcd(R,pell_trace(T,R)-2));
    check_torus(bits==expected_bits[j] && common==1,"Pell order certificate");
    if(b==483, for(i=1,#models,check_torus(models[i]%12==5
      && gcd(models[i],pell_trace(T,models[i])-2)==1,"483 replacement control")));
    print("b=",b,", exponent bits ",bits,", gcd(R,Tr((2+sqrt(3))^T)-2)=",common);
    if(b==739 && getenv("ABC_739_EXTENDED_TRIAL")=="1",
      check_torus(factor(R,10^10)==Mat([R,1]),"complete bounded division at 739");
      print("At 739 the 2161-digit residual has no prime divisor through 10^10.");
    );
  );
}

{
  my(controls=[[42366179,6157013,1539253,3078507],[23635266531,414285317,103571329,207142659]]);
  for(j=1,#controls,
    my(b=controls[j][1],q=controls[j][2],n=controls[j][4],f=factor(n));
    check_torus(isprime(q) && b%256==227 && q%12==5,"original-row prime-power control");
    check_torus(valuation(lift(1+169*Mod(29,q^2)^(2*b)),q)==1,"valuation on original row");
    check_torus(znorder(Mod(29,q)^4)==controls[j][3] && (pell_trace(n,q)-2)%q==0,"control orders");
    for(i=1,matsize(f)[1],check_torus((pell_trace(n/f[i,1],q)-2)%q!=0,"exact norm-one order"));
  );
  check_torus(6157013+1==6*1013^2 && 414285317-1==4*10177^2
    && isprime(1013) && isprime(10177),"prime-power endpoints");
}
