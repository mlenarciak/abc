\\ Multiplicative-order, smoothness and subgroup certificates on the original rows.
check_order(c, msg) = if(!c, error(msg));
{
  my(bound=1100000, smooth=10000, E=1);
  my(rows=[227,483,739], known=[2434270510565,158974925,305]);
  my(bases=[5,61,6358997]);
  check_order(vector(3,j,znorder(Mod(29,bases[j])))==[2,12,227107],"local orders");
  check_order(znorder(Mod(29,305))==12 && lift(Mod(13,305)*29^739)==172,"739 subgroup");
  check_order(lift(Mod(29,305)/169)==11 && lift(Mod(11,305)^2)==121 && lift(Mod(11,305)^4)==1,"mixed fourth root");
  forprime(q=2,bound,E*=q^logint(bound,q));
  check_order(logint(E,2)+1==1586512,"least common multiple bit count");
  for(j=1,#rows,
    my(b=rows[j],U=13*29^b,K=(U^2+1)/2,T=E);
    check_order(K%5==0 && K%29==15 && kronecker(29,K)==-1,"cofactor character");
    forprime(q=2,smooth,T*=q^(logint(K,q)-logint(bound,q)));
    my(G=gcd(K,lift(Mod(29,K)^(4*T))-1));
    check_order(G==known[j] && G^4<29^(3*b) && gcd(K/G,G)==1,"smooth-order divisor");
    print("b=",b,", exponent bits ",logint(T,2)+1,", exact gcd ",G,", (29/(K/G))=",kronecker(29,K/G));
  );
  check_order(kronecker(29,5)==1 && kronecker(29,6358997)==1,"483 exterior witness");
  print("Every qualifying prime on these rows has order of 29^4 above 1100000 with a prime factor above 10000.");
}
