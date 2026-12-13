\\ Independent PARI/GP check for Note 00A. Use gp -fq quartic_box.gp > table.csv
\\ The full default run can take hours. Set B = 2000 for the shorter Note 00 check.
default(factor_proven, 1);
B = 32768;
check(ok, msg) = if(!ok,error(msg));
rrad(n) = {my(f=factor(n));prod(i=1,matsize(f)[1],f[i,1])};
scan(B) = {
  my(R=vector(2*B,i,rrad(i)), count=0, hits=0, best=0, pair=[]);
  forstep(r=3,B,2,
    if(r%3==0,next);
    my(r4=r^4,r63=r^63, rr=R[r]);
    forstep(s=1,r-1,2,
      if(s%3==0||gcd(r,s)>1,next);
      count++;
      my(J=rr*R[s]*R[r-s]*R[r+s]/2);
      if((2*J^2)^8>=r63,next);
      my(F=r4+s^4,D=core(F),w=J^2*D);
      if(w^8<r63,
        my(h=sqrtint(F/D));
        check(D*h^2==F&&issquarefree(D)&&rrad(r*s*(r-s)*(r+s))==J,"factorization");
        if(r^63/w^8>best,best=r^63/w^8;pair=[r,s]);
        print(r,",",s,",",J,",",D,",",h);
        hits++
      )
    )
  );
  if(B==2000,check([count,hits,pair]==[202930,127,[1331,113]],"short box"));
  if(B==32768,check([count,hits,pair]==[54397479,830,[15859,17]],"full box"))
};
iferr(scan(B),E,print(E);quit(1));
quit(0);
