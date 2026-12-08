\\ Degrees and full (bad prime, minimal discriminant valuation, Tamagawa number) rows.
check_model(model, expectedN, expectedDegree, expectedLocal) = {
  my(E=ellminimalmodel(ellinit(model)), N=ellglobalred(E)[1], primes=factor(N)[,1]);
  my(degree=ellmoddegree(E), red=vector(#primes,j,
    my(p=primes[j]); [p,valuation(E.disc,p),elllocalred(E,p)[4]]));
  if(N!=expectedN || degree!=expectedDegree || red!=expectedLocal,error("elliptic data"));
  print([N,degree,red]);
  E
};
{
my(B=[2400,4374,6560], levels=[1680,3360,9840], degrees=[24576,107520,294912]);
my(expected=[[[2,14,4],[3,2,2],[5,4,4],[7,8,8]],
             [[2,6,2],[3,14,2],[5,8,8],[7,2,2]],
             [[2,14,4],[3,16,16],[5,2,2],[41,2,2]]]);
for(j=1,#B, my(b=B[j],E=check_model([0,b-1,0,-b,0],levels[j],degrees[j],expected[j]));
  if(#factor(elldivpol(E,2))[,1]!=3,error("2-torsion")));
my(optimal=[[0,-1,0,3360,-57600],[0,1,0,-78240,-8441100]]);
for(j=1,2,if(ellmoddegree(ellinit(optimal[j]))!=[3072,36864][j],error("optimal target")));
my(xs=[52,5234], known=[5280,25920]);
for(j=1,2, my(x=xs[j],y=sqrtint(x^3+17));
  if(y^2!=x^3+17,error("Hall point"));
  my(E=check_model([-3*x,2*y],29376,known[j],[[2,6,1],[3,3,1],[17,1,1]]));
  for(ell=2,3,if(!polisirreducible(elldivpol(E,ell)),error("division polynomial"))));
}
