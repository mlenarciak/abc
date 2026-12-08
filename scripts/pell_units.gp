\\ Test the maximal-order generator, including cases with a nontrivial square part.
{
my(seen=Map(), total=0, imprimitive=0, largest=[0,0,0,0], p, U, D, Y, eps);
for(a=0,4, for(b=0,8,
  U=13^a*29^b; p=core(U^2+1,1); D=p[1]; Y=p[2];
  if(D%8!=2 || D*Y^2!=U^2+1 || !issquarefree(D),error("squarefree decomposition"));
  eps=quadunit(4*D);
  if(trace(eps)!=2*U || norm(eps)!=-1,error("wrong maximal-order unit"));
  if(mapisdefined(seen,D),error("field repeated")); mapput(seen,D,1);
  if(Y>1,imprimitive++); if(Y>largest[1],largest=[Y,a,b,D]); total++;
));
print("fundamental units=",total,", with square part Y>1=",imprimitive,", largest [Y,a,b,D]=",largest);
eps=quadunit(8);
if(trace(eps^3)!=14 || trace(eps^5)!=82 || norm(eps)!=-1,error("support restrictions"));
}
