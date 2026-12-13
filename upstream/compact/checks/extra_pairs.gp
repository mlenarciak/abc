\\ Independent complement to the original odd-pair enumeration.
\\ From this directory use e.g. echo 'scan(2,1024)' | gp -fq -s 256M extra_pairs.gp
\\ Each row r visits every coprime (r,v) with 0<v<r and gcd(r*v,6)>1.
default(factor_proven, 1);
rrad(n) = {my(f=factor(n));prod(i=1,matsize(f)[1],f[i,1])};
scan(A,B) = {
  if(A<2 || A>B || B>32768, error("invalid rows"));
  my(R=vector(2*B,i,rrad(i)),n=0,k=0);
  for(r=A,B,
    my(rr=R[r], f=r^4, cap=r^63, allv=(gcd(r,6)>1));
    for(v=1,r-1,
      if((!allv && gcd(v,6)==1) || gcd(r,v)>1, next);
      n++;
      my(c=f+v^4,d=core(c),J=rr*R[v]*R[r-v]*R[r+v]/if(r%2 && v%2,2,1));
      if((J^2*d)^8<cap,
        my(h=sqrtint(c/d));
        if(d*h^2!=c || !issquarefree(d) || rrad(r*v*(r-v)*(r+v))!=J, error("bad factorization"));
        print("pair ",[r,v,J,d,h]);
        k++
      )
    );
    if(r%1024==0,print("row ",r," pairs ",n," hits ",k))
  );
  print("SUMMARY ",[A,B,n,k]);
};
