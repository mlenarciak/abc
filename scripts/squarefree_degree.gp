default(realprecision,24);
{for(i=1,3,
  my(b=[-1,0,1][i],E=ellinit([0,0,1,-1,b]),N=ellglobalred(E)[1],d=ellmoddegree(E));
  if(N!=abs(E.disc) || !issquarefree(N),error("conductor and discriminant"));
  my(L=lfun(lfunsympow(E,2),2),pred=N*L/(2*Pi*E.area));
  if(abs(pred-d)>10^-16,error("area normalization"));
  printf("b=%d N=%d degree/Manin^2=%s via primitive symmetric square %.12f\n",b,N,d,pred);
);}
{for(i=1,2,
  my(b=[330,221220780][i],fac=[[13,47,59,1307],[13,23,37,61,73,1259,10883,31321]][i],E=ellinit([0,0,1,-1,b]),N=abs(E.disc));
  if(b%165 || !vecprod(vector(#fac,j,isprime(fac[j]))) || #Set(fac)!=#fac || vecprod(fac)!=N,error("squarefree control"));
  printf("b=%d N=%d components=%d forced divisor=%d scaled period area=%.12f\n",b,N,#fac,2^(#fac-1),E.area*N^(1/6));
);}
