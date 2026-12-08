\\ Independent level, minimal model, area, coefficient and exact degree controls.
area(e)=abs(imag(conj(e.omega[1])*e.omega[2]));
{
my(es=[[0,1,1,-18,24],[0,-1,0,-3,2],[1,-1,0,-27,81],[1,-1,1,-15,87],[0,0,0,-40,100]]);
for(j=1,#es,
 my(e=ellminimalmodel(ellinit(es[j])),t=ellminimalmodel(elltwist(e,5)),N=ellglobalred(e)[1]);
 if(N!=ellglobalred(t)[1] || t.disc!=e.disc*5^6,error("level or discriminant"));
 if(elllocalred(e,5)[2]!=3 || elllocalred(t,5)[2]!=-3,error("Kodaira type"));
 if(abs(area(e)/area(t)-5)>1.e-20 || ellmoddegree(t)!=5*ellmoddegree(e),error("area or degree"));
 if(apply(abs,ellan(e,mfsturm([N,2])))!=apply(abs,ellan(t,mfsturm([N,2]))),error("absolute coefficients"));
 print([N,ellmoddegree(e),ellmoddegree(t)]);
);
my(bs=[1,2,3,4,5,7,9,11],ps,rat);
for(j=1,#bs,my(b=bs[j],x=29^b,z=169*x^2,fs=core(z+1,1),D=fs[1],Y=fs[2],d=D/2,
 e=ellminimalmodel(ellinit([0,2*Y*D,0,z*D,0])),t=ellminimalmodel(elltwist(e,d)));
 if(e.disc!=64*z^2*D^3 || e.c4!=16*D*(z+4) || e.j!=64*(z+4)^3/z^2,error("invariants"));
 if(ellglobalred(e)[1]!=96512*d^2 || ellglobalred(t)[1]!=96512*d^2 || t.disc!=e.disc*d^6,error("Frey conductor"));
 ps=factor(d)[,1];for(i=1,#ps,if(elllocalred(e,ps[i])[2]!=3 || elllocalred(t,ps[i])[2]!=-3,error("moving type")));
 if(abs(area(e)/(d*area(t))-1)>1.e-18,error("twisted Frey period"));
 rat=area(e)*sqrt(2.*d)*13*x/(Pi*log(13.*x));
 print([b,Y,#ps,precision(rat,8)]);
);
if(lift(Mod(169,625)*Mod(29,625)^(2*5603)+1)!=375,error("overlap example"));
default(realprecision,150);
for(j=1,2,my(b=[51,227][j],u=13*29^b,z=u^2,D=z+1,d=D/2,
 e=ellinit([0,2*D,0,z*D,0]),ratio=area(e)*sqrt(2.*d)*u/(Pi*log(1.*u)));
 if(abs(ratio-1)>[.012,.003][j],error("archimedean proxy"));
 printf("period proxy, b=%d, ratio=%.8f\n",b,ratio);
);
print("8 factored Frey inputs; common prime 5 in D and Y at b=5603; 5 direct same-level degree comparisons");
}
