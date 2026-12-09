aux(z,m) = -m^3 - 112*m^2*z + 28*m^2 - 224*m*z + 210*m + 7*z^2 - 48*z + 140;
if(z^6*aux(z,1/z^2) != (z-1)^7*(7*z+1), error("polynomial identity"));
if(170^3+(112+28)*170^2+(224+210)*170+7*14^2+48*14+140 != 9034964, error("quarter-bound constant"));
if(464*169^2 != 13252304, error("regulator threshold"));

hit(p,j) = {
  my(u = 13*Mod(29,p^3)^(227+256*j), digit = lift(u^2+1)/p^2);
  if(denominator(digit) != 1 || digit%p == 0, error("hit has wrong valuation"));
  [lift(u)%p^2, digit, kronecker(digit,p), valuation(p-kronecker(digit,p),29)]
};
if(hit(5,1) != [7,2,-1,0], error("first control"));
if(hit(233,24585) != [27405,218,1,1], error("nontrivial 29-part"));
if(hit(509,26261) != [163690,392,-1,0], error("inert orientation control"));
if(hit(509,155547) != [163690,4,1,0], error("split orientation control"));

ringclasses(disc) = vector(4,k,quadclassunit(disc*5^(2*(k-1)))[1]);
if(ringclasses(296) != [2,8,8,8], error("split ring class tower"));
if(ringclasses(1832) != [2,12,12,12], error("inert ring class tower"));
discpart = 160840226;
aa = 12663499616035272674404175466961;
bb = 892270756106217507031153536;
if(aa^2-discpart*bb^2 != 5^88 || bb%5==0, error("split principal ideal"));
rs = [370,471];
if(vector(2,i,(rs[i]^2-discpart)%841) != [0,0], error("split embeddings"));
localratio(s) = lift((Mod(aa+s*bb,841)/(aa-s*bb))^28);
if(vector(2,i,localratio(rs[i])) != [407,436], error("Frobenius difference"));
print("Seventh-order polynomial identity and both constants checked.");
print("Four progression square hits checked, including opposite splitting signs at 509.");
print("Ordinary class numbers at conductors 1, 5, 25, 125: [2,8,8,8] for D=74 and [2,12,12,12] for D=458.");
print("At b=3 the ideal generator has norm 5^88 and its local ratio to the power 28 is 407 or 436 modulo 841.");
