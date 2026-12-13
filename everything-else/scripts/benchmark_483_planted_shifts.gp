\\ One shifted Laurent pivot, an exact Chebyshev bound, and recovery of a planted positive solution.

check(ok, msg) = if(!ok, error(msg));

cheb_coordinates(f, D) = {
  my(rest=f, v=vector(D+1));
  forstep(j=D, 0, -1,
    my(t=polchebyshev(j,1,'x));
    v[j+1]=polcoef(rest,j)/polcoef(t,j);
    rest-=v[j+1]*t;
  );
  check(rest==0,"incomplete Chebyshev expansion");
  v;
};

planted_shifts() = {
  my(p=1009, c=13, Q=378006348733, D=14, L=8, n=D+1);
  my(h=36000, center=206521, lo=center-h, hi=center+h, Z=center+h*'x);
  my(f=vector(n), A=0);
  check(isprime(p) && Q==p^2*c^5 && lo==p*c^2,"incorrect planted interval");

  \\ For p=1 mod 4 use (p-1)(p-5) modulo 32. The two odd cosets at 3 and 11
  \\ have roots {1,2} and {3,8}. Combine the monic coefficients modulo 32,3,11.
  my(u=lift(chinese([Mod(-6,32),Mod(0,3),Mod(0,11)])));
  my(v=lift(chinese([Mod(5,32),Mod(2,3),Mod(2,11)])));
  if(2*u>1056,u-=1056);
  check([u,v]==[-198,101] && (p^2+u*p+v)/1056==775,"bad CRT-shift numerator");
  check(Set(vector(10,k,lift(Mod(Q,11)^3*Mod(k,11)^5)))==[3,8],"wrong fifth-power coset");
  for(k=0,1055,if(k%4==1 && k%3 && (k%11==3 || k%11==8),
    check((k^2+u*k+v)%1056==0,"shift fails at an eligible residue")));
  for(e=-L,D-L,
    my(a,b);
    if(e<0,b=e%2;a=(5*b-e)/2, a=(-3*e)%5;b=(e+2*a)/5);
    check(5*b-2*a==e,"wrong Laurent pivot");
    A+=a-2*b;
    f[e+L+1]=Q^(a-2*b)*Z^(e+L);
  );
  \\ The last pivot is c^2*p^2 at e=6. Only the existing e=1 and e=-4 rows enter.
  f[n]=(f[n]+u*f[L+2]+v*f[L-3])/1056;
  check(A==14 && subst(f[n],'x,-1)==lo^L*c^2*775,"incorrect shifted row at the endpoint");
  my(coords=vector(n,j,cheb_coordinates(f[j],D)), M=matrix(n,n,i,j,coords[j][i]));
  my(det0=Q^A*h^(D*n/2)/2^(D*(D-1)/2), det1=abs(matdet(M)));
  check(det0==1056*det1,"wrong exact determinant saving");
  my(alpha=10000/7299, cost=(n^2*alpha^D)^n, target=lo^(4*L*n));
  check(cost*det1^4<target && cost*det0^4>=target,"expected shifted-only width certificate");

  my(d=denominator(M), change=qflll(d*M), coeff=change[,1], cv=M*coeff);
  check(abs(matdet(change))==1 && sum(i=1,n,abs(cv[i]))<lo^L,"LLL polynomial too large");
  check(coeff[n]%1056!=0,"the returned vector did not use the enlarged lattice");
  my(P=sum(i=1,n,coeff[i]*f[i]));
  check(P!=0 && subst(P,'x,-1)==0,"missing planted boundary root");
  my(in_z=subst(P,'x,('z-center)/h), roots=nfroots(,in_z), found=List());
  for(j=1,#roots,
    my(z=roots[j]);
    if(denominator(z)!=1 || z<lo || z>hi,next);
    my(cc=Q/z^2, pp=z^5/Q^2);
    if(denominator(cc)==1 && denominator(pp)==1 && isprime(pp) && pp^2*cc^5==Q,
      listput(found,[z,pp,cc]));
  );
  check(Vec(found)==[[170521,1009,13]],"failed exact root recovery");
  print("D=14, h=36000, determinant divisor=1056, recovered ",Vec(found));
};

planted_shifts();
