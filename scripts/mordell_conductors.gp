\\ Elliptic and induced conductor exponents for six exact squarefree decompositions.
check_conductors(b) = {
  my(t=b%3,c=13*29^t,w=29^(b\3),z=(13*29^b)^2,dy=core(z+1,1),D=dy[1],Y=dy[2]);
  my(E=ellinit([0,0,0,-3*c^2*w^2*D,2*c^2*Y*D^2]));
  my(K=nfinit('s^2-D), EK=ellinit([0,0,0,-3*c^2*w^2,2*c^2*Y*Mod('s,K.pol)],K));
  my(primes=[2,3,13,29], f3=if(t,3,2), f29=if(t,2,0));
  my(local=vector(4,j,elllocalred(E,primes[j])[1]));
  my(induced=vector(4,j,
    my(p=primes[j],places=idealprimedec(K,p));
    2*valuation(K.disc,p)+sum(k=1,#places,places[k].f*elllocalred(EK,places[k])[1])));
  if(local!=[8,f3,2,f29] || induced!=[14,2*f3,4,2*f29],error("fixed conductors"));
  if(ellglobalred(E)[1]!=2^8*3^f3*13^2*29^f29*(D/2)^2,error("rational conductor"));
  my(moving=factor(D/2)[,1]);
  for(i=1,#moving,
    my(p=moving[i],place=idealprimedec(K,p)[1]);
    if(elllocalred(E,p)[1]!=2 || elllocalred(EK,place)[1]!=0,error("moving conductor"))
  );
  print([b,D,Y,local,induced]);
};
for(b=0,5,check_conductors(b));

\\ Fourier saturation inputs, independently of the Lean point-count calculation.
{
my(rows=[[0,37,5],[0,61,7],[1,61,5],[1,67,13],[2,67,3],[2,577,34]]);
for(i=1,#rows,
  my(r=rows[i][1],q=rows[i][2],mag=rows[i][3],z=lift(Mod(169,q)*Mod(29,q)^(2*(227+256*r))));
  my(e=ellinit([0,0,0,-3*z*(z+1),-2*z*(z+1)^2],q));
  if(!isprime(q) || Mod(29,q)^1536!=1 || kronecker(lift(Mod(z+1,q)/2),q)!=-1
     || abs(ellap(e))!=mag,error("imaginary trace certificate"));
  print([r,q,mag])
);
}
