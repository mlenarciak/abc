\\ Local data and Frobenius certificates for the four-curve Frey isogeny class.
\\ GP's default batch error recovery can exit successfully; trap errors explicitly.
checkfrey(verified, label) = if(!verified, error(label));

freychecks() = {
  my(qs=[3,7,17,257], traces=[0,0,2,-14]);
  my(ells=[3,5,7,11,13,17,19,37,43,67,163]);
  my(witness=[7,3,17,3,7,3,7,257,17,17,17]);
  for(i=1,#qs,
    checkfrey(lift(Mod(29,qs[i])^512)==1,"trace periodicity")
  );
  forstep(b=227,739,256,
    my(U=13*29^b,t=U^2,E=ellinit([0,t-1,0,-t,0]),loc=elllocalred(E,2));
    checkfrey([loc[1],loc[2],loc[4]]==[5,3,2],"2-adic conductor, type III and Tamagawa");
    checkfrey(valuation(E.disc,2)==6,"minimal discriminant valuation at 2");
    for(i=1,#qs,
      checkfrey(E.disc%qs[i]!=0 && ellap(E,qs[i])==traces[i],"good Frobenius trace")
    );
    for(i=1,2,
      my(q=[13,29][i]);
      checkfrey(elllocalred(E,q)[1]==1 && ellap(E,q)==1,"split reduction at 13 and 29")
    )
  );
  for(i=1,#ells,
    my(l=ells[i],q=witness[i],a=traces[setsearch(qs,q)]);
    checkfrey(q!=l && kronecker(a^2-4*q,l)==-1,"irreducibility witness")
  );
  for(i=1,2,
    my(U=[99,377][i],q=[13,5][i],t=U^2,F=t+1);
    my(E=ellinit([0,t-1,0,-t,0]),k=valuation(F,q),red=elllocalred(E,q));
    checkfrey(k==[2,1][i],"control multiplicity");
    checkfrey(valuation(ellminimalmodel(E).disc,q)==2*k && red[4]==2*k,"center of star");
    checkfrey(ellglobalred(E)[1]==32*factorback(factor(2*U*F)[,1])/2,"control conductor");
    for(j=1,3,
      my(r=[0,1,-t][j],a=3*r+t-1,c=3*r^2+2*(t-1)*r-t);
      my(G=ellinit([0,-2*a,0,a^2-4*c,0]),D=ellminimalmodel(G).disc);
      my(order=[4,1,1][j]*k,localq=elllocalred(G,q));
      checkfrey(!issquare(c),"unique 2-torsion on leaf");
      checkfrey(D==256*c*(a^2-4*c)^2,"global minimal discriminant on leaf");
      checkfrey(elllocalred(G,2)[1]==5,"leaf conductor at 2");
      checkfrey(valuation(D,q)==order && localq[4]==order && ellap(G,q)==1,"split leaf at q")
    )
  )
};

iferr(freychecks(), err, print(err); quit(1));
print("Frey degree checks passed: three progression rows, eleven isogeny witnesses and two controls.");
