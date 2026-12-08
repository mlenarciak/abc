\\ Reconstruct the tame-level-25 Hecke correspondences at 23. Run with gp -fq -s 256M.
charP = 23;
seriesLength = 330;

etaUnit(k) = {
  prod(j=1,seriesLength\k,1-q^(k*j)+O(q^(seriesLength+1)))
};
hSeries = etaUnit(1)/etaUnit(25)/q * Mod(1,charP);
t25 = Mod(5,charP)/x;
t5 = t25*(t25^4 + 5*t25^3 + 15*t25^2 + 25*t25 + 25);
jOfH = (t5^2 + 10*t5 + 5)^3/t5;
jSeries = ellj(q+O(q^seriesLength))*Mod(1,charP);
if(valuation(subst(jOfH,x,hSeries)-jSeries,q)<100,error("insufficient j agreement"));
if(max(poldegree(numerator(jOfH)),poldegree(denominator(jOfH)))!=30,error("j degree"));

fieldGen = ffgen(ffinit(charP,2,'a),'a);
jValues = [0,1728%charP,19];
if(ellap(ellinit(ellfromj(Mod(19,charP))),charP)!=0,error("j=19 ordinary"));
vertices = List();
fiberSizes = [0,0,0];
{
  for(k=0,charP^2-1,
    my(t=k%charP+(k\charP)*fieldGen);
    my(den=subst(denominator(jOfH),x,t));
    if(den==0,next);
    my(jt=subst(numerator(jOfH),x,t)/den);
    for(i=1,#jValues,
      if(jt==jValues[i],
        listput(vertices,t);
        fiberSizes[i]++;
      )
    )
  );
}
if(fiberSizes!=[10,16,30],error("wrong supersingular fibers"));

correspondencePolynomial(ell) = {
  my(m=ell+1,second=subst(hSeries,q,q^ell));
  my(series=List(),monomials=List());
  for(i=0,m,
    for(j=0,i,
      my(s=hSeries^i*second^j, term=x^i*y^j);
      if(i!=j,s+=hSeries^j*second^i;term+=x^j*y^i);
      listput(series,s);
      listput(monomials,term);
    )
  );
  my(pole=(1+ell)*m);
  my(coeffs=matrix(2*pole+6,#series,i,j,polcoef(series[j],i-pole-1)));
  my(kernel=matker(coeffs));
  if(matsize(kernel)[2]!=1,error("correspondence not determined"));
  sum(j=1,#series,kernel[j,1]*monomials[j])
};

brandtMatrix(ell) = {
  my(poly=correspondencePolynomial(ell),mat=matrix(#vertices,#vertices));
  for(i=1,#vertices,
    my(f=subst(poly,x,vertices[i]));
    for(j=1,#vertices,
      while(poldegree(f)>0 && subst(f,y,vertices[j])==0,
        mat[j,i]++;
        f=f\(y-vertices[j]);
      )
    );
    if(sum(j=1,#vertices,mat[j,i])!=ell+1,error("missing isogenies"));
  );
  mat
};

recoverWeights(mat) = {
  my(w=vector(#vertices));
  w[1]=1;
  for(pass=1,#vertices,
    for(i=1,#vertices,
      if(w[i],
        for(j=1,#vertices,
          if(mat[j,i],
            my(candidate=w[i]*mat[i,j]/mat[j,i]);
            if(w[j] && w[j]!=candidate,error("weight conflict"));
            w[j]=candidate;
          )
        )
      )
    )
  );
  if(vecmin(w)==0,error("disconnected graph"));
  w/vecmin(w)
};

T2=brandtMatrix(2);
T3=brandtMatrix(3);
weights=recoverWeights(T2);
if(vecsum(weights)!=58 || vecmax(weights)!=2,error("mass normalization"));
if(matdiagonal(weights)*T3!=T3~*matdiagonal(weights),error("T3 balance"));
if(T2*T3!=T3*T2,error("Hecke commutation"));

checkCurve(curve,expectedHist,expectedDegree,sign23) = {
  my(id=matid(#vertices));
  my(relations=matconcat([T2-ellap(curve,2)*id;T3-ellap(curve,3)*id]));
  my(kernel=matker(relations));
  if(matsize(kernel)[2]!=1,error("eigenspace dimension"));
  my(v=Vec(kernel[,1]));
  v/=gcd(v);
  if(gcd(v)!=1 || denominator(v)!=1 || vecsum(v)!=0,error("nonprimitive divisor"));
  my(keys=Set(vector(#v,i,[weights[i],v[i]])));
  my(hist=vector(#keys,j,[keys[j][1],keys[j][2],sum(k=1,#v,[weights[k],v[k]]==keys[j])]));
  if(hist!=expectedHist,error("histogram mismatch"));
  my(norm=sum(k=1,#v,weights[k]*v[k]^2));
  my(pairingContent=gcd(vector(#v,i,weights[i]*v[i]-weights[1]*v[1])));
  if(pairingContent!=1 || norm/pairingContent!=expectedDegree,error("projector denominator"));
  my(cp=valuation(ellminimalmodel(curve).disc,charP));
  if(cp!=1 || ellap(curve,charP)!=sign23,error("local data"));
  if(ellglobalred(curve)[1]!=575 || #ellisomat(curve,,1)[1]!=1,error("isogeny class"));
  if(norm!=expectedDegree || ellmoddegree(curve)!=norm,error("degree mismatch"));
  print("[weight,coefficient,count] = ",hist);
  print("a23 = ",sign23,", norm = ",norm,", geometric component order = ",cp,", projector denominator = ",norm/pairingContent);
  v~
};

E=ellinit([0,1,1,-18,24]);
twist=ellinit(elltwist(E,5));
hist1=[[1,-2,4],[1,-1,12],[1,0,22],[1,1,12],[1,2,4],[2,0,2]];
hist2=[[1,-4,4],[1,-3,4],[1,-2,6],[1,-1,8],[1,0,10],[1,1,8],[1,2,6],[1,3,4],[1,4,4],[2,-2,1],[2,2,1]];
print("supersingular fibers at 0,1728,19: ",fiberSizes);
vOriginal=checkCurve(E,hist1,56,1);
vTwist=checkCurve(twist,hist2,280,-1);

\\ One row per source vertex, with [target, signed multiplicity] entries.
{
signedTargets = [
  [[9,-1], [25,1], [27,1], [48,-1]],
  [[34,1], [41,1], [49,-1], [53,-1]],
  [[5,-1], [16,1], [39,-1], [47,1]],
  [[13,1], [15,-1], [35,-1], [45,1]],
  [[3,-1], [16,1], [39,1], [47,-1]],
  [[19,1], [23,-1], [30,-1], [32,1]],
  [[8,-1], [17,1], [24,-1], [56,1]],
  [[7,-1], [17,-1], [24,1], [56,1]],
  [[1,-1], [25,-1], [27,1], [48,1]],
  [[18,-1], [40,1], [51,1], [54,-1]],
  [[29,-1], [31,1], [46,-1], [55,1]],
  [[22,-1], [42,1], [44,1], [50,-1]],
  [[4,1], [15,1], [35,-1], [45,-1]],
  [[20,-2], [21,2]],
  [[4,-1], [13,1], [35,1], [45,-1]],
  [[3,1], [5,1], [39,-1], [47,-1]],
  [[7,1], [8,-1], [24,1], [56,-1]],
  [[10,-1], [40,1], [51,-1], [54,1]],
  [[6,1], [23,-1], [30,1], [32,-1]],
  [[14,-1], [20,1]],
  [[14,1], [21,-1]],
  [[12,-1], [42,1], [44,-1], [50,1]],
  [[6,-1], [19,-1], [30,1], [32,1]],
  [[7,-1], [8,1], [17,1], [56,-1]],
  [[1,1], [9,-1], [27,-1], [48,1]],
  [[28,1], [33,-1], [38,-1], [52,1]],
  [[1,1], [9,1], [25,-1], [48,-1]],
  [[26,1], [33,-1], [38,1], [52,-1]],
  [[11,-1], [31,1], [46,1], [55,-1]],
  [[6,-1], [19,1], [23,1], [32,-1]],
  [[11,1], [29,1], [46,-1], [55,-1]],
  [[6,1], [19,-1], [23,1], [30,-1]],
  [[26,-1], [28,-1], [38,1], [52,1]],
  [[2,1], [41,-1], [49,-1], [53,1]],
  [[4,-1], [13,-1], [15,1], [45,1]],
  [[36,-1], [43,1]],
  [[37,1], [43,-1]],
  [[26,-1], [28,1], [33,1], [52,-1]],
  [[3,-1], [5,1], [16,-1], [47,1]],
  [[10,1], [18,1], [51,-1], [54,-1]],
  [[2,1], [34,-1], [49,1], [53,-1]],
  [[12,1], [22,1], [44,-1], [50,-1]],
  [[36,2], [37,-2]],
  [[12,1], [22,-1], [42,-1], [50,1]],
  [[4,1], [13,-1], [15,-1], [35,1]],
  [[11,-1], [29,1], [31,-1], [55,1]],
  [[3,1], [5,-1], [16,-1], [39,1]],
  [[1,-1], [9,1], [25,1], [27,-1]],
  [[2,-1], [34,-1], [41,1], [53,1]],
  [[12,-1], [22,1], [42,-1], [44,1]],
  [[10,1], [18,-1], [40,-1], [54,1]],
  [[26,1], [28,-1], [33,1], [38,-1]],
  [[2,-1], [34,1], [41,-1], [49,1]],
  [[10,-1], [18,1], [40,-1], [51,1]],
  [[11,1], [29,-1], [31,-1], [46,1]],
  [[7,1], [8,1], [17,-1], [24,-1]]
];
}
twistOperator=matrix(56,56);
{
  for(source=1,#signedTargets,
    my(col=signedTargets[source]);
    for(k=1,#col,
      my(target=col[k][1],coefficient=col[k][2]);
      if(twistOperator[target,source],error("duplicate signed target"));
      twistOperator[target,source]=coefficient;
    )
  );
}
if(sum(i=1,#signedTargets,#signedTargets[i])!=212,error("entry count"));
if(matdiagonal(weights)*twistOperator!=twistOperator~*matdiagonal(weights),error("twist balance"));
T7=brandtMatrix(7);
{
  for(k=1,3,
    my(T=[T2,T3,T7][k]);
    if(T*twistOperator!=-twistOperator*T,error("quadratic Hecke relation"));
  );
}
if(twistOperator^4!=5*twistOperator^2 || matrank(twistOperator)!=44,error("polynomial/rank"));
if(vector(56,i,1)*twistOperator!=vector(56,i,0),error("degree-zero image"));
if(twistOperator*vOriginal==-vTwist,vTwist=-vTwist);
if(twistOperator*vOriginal!=vTwist || twistOperator*vTwist!=5*vOriginal,error("primitive factors"));
saturationIndex=gcd(vector(56,i,gcd(vector(56,j,vOriginal[i]*vTwist[j]-vOriginal[j]*vTwist[i]))));
if(saturationIndex!=2,error("saturation index"));
print("Twist matrix: 212 nonzero entries, rank 44, signed Hecke relations at 2,3,7.");
print("Primitive line factors 1 and 5; saturation index 2; fourth power equals five times the square.");
