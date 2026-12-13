\\ Exact check of the weighted endpoint at p/q=1/16.
\\ Increase the argument of quartic_scan to explore a larger finite box.
wc_assert(ok, label) = if(!ok,error(label));
wc_rad(n) = {my(f=factor(n));prod(i=1,matsize(f)[1],f[i,1])};
quartic_scan(B) = {
  my(R=vector(2*B,i,wc_rad(i)), X=List(), count=0, best=0, pair=[]);
  forstep(r=3,B,2,
    if(r%3==0,next);
    my(r4=r^4,r63=r^63);
    forstep(s=1,r-1,2,
      if(s%3==0||gcd(r,s)>1,next);
      count++;
      \\ The two even factors share 2 exactly once in the radical.
      my(J=R[r]*R[s]*R[r-s]*R[r+s]/2,F=r4+s^4,D=core(F),w=J^2*D);
      if(w^8<r63,
        my(h=sqrtint(F/D));
        wc_assert(D*h^2==F&&issquarefree(D)&&wc_rad(r*s*(r-s)*(r+s))==J,"factorization");
        if(r63/w^8>best,best=r63/w^8;pair=[r,s]);
        listput(X,[r,s,J,D,h])
      )
    )
  );
  [count,Vec(X),pair]
};
wc_result=quartic_scan(2000);
wc_rows=wc_result[2];
wc_assert(wc_result[1]==202930&&#wc_rows==127,"box counts");
wc_assert(wc_result[3]==[1331,113],"maximum");
wc_assert(sum(i=1,#wc_rows,wc_rows[i][5]>1)==45,"square parts");
wc_assert(sum(i=1,#wc_rows,wc_rows[i][2]==1)==31,"s=1");
wc_moments=vector(5,j,sum(i=1,#wc_rows,wc_rows[i][j]^3));
wc_assert(wc_moments==[174035415609,24259252499,1862460660373461304412479607592,11357440189550967698864107683747219871928,1722842352887],"cubic checksums");

\\ Independently check all square factors at the first 12 exponents.
{
  for(b=0,11,
    my(x=29^b,F=169*x^2+1,D=core(F),H=sqrtint(F/D),R=wc_rad((F-1)*F));
    wc_assert(D*H^2==F&&issquarefree(D),"kernel");
    wc_assert(H*R<=377*F&&R^2<=377^2*F*D,"charge");
    wc_assert((H^4>=x^3)==(b==0),"small hits");
    wc_assert((D^2<=170^2*x)==(b==0),"small kernel region")
  )
}
print("PARI/GP checked 202930 pairs, 127 exceptions and 12 benchmark exponents.");
