\\ Period thirteen from the opposite-sign chart of the period-nine trace.
need(ok,msg)=if(!ok,error(msg));
digit(x)=[x,1;1,0];
wordmat(w)={my(h=matid(2)); for(i=1,#w,h=h*digit(w[i])); h};
halfword(a,f)=[a-1,1,a*f^3-1,a*f-1,1,a*f^2-1];

\\ Recover the ordinary simple continued fraction directly from the radicand.
sqrtperiod(m)={
  my(t=sqrtint(m),n=0,q=1,d=t,period=List());
  need(t^2<m,"nonsquare radicand");
  while(1,
    n=d*q-n;
    need((m-n^2)%q==0,"complete quotient division");
    q=(m-n^2)/q;
    d=(t+n)\q;
    listput(period,d);
    if(d==2*t,break)
  );
  Vec(period)
};

checkwords()={
  my(a='a,b='b,c='c,d='d,v='v,f=a*v-1,word=halfword(a,f));
  my(h=wordmat(word),s=h*h~,p=s[1,1],off=s[1,2],bottom=s[2,2],last=a*f^4-v);
  need(wordmat([a-1,1,b-1,c-1,1,d-1])==wordmat([a,-b,-c,d]),"general sign identity");
  need(h==wordmat([a,a*(-f)^3,a*(-f),a*(-f)^2]),"signed branch");
  need(p*bottom-off^2==1 && last*off+bottom==p*f^4,"Pell row");
  my(t=last/2,u=t*p+off,m=t^2+f^4);
  need(digit(t)*s*digit(last)*digit(t)^-1==[u,m*p;p,u],"continued fraction fixed point");
  need(u^2+1==m*p^2,"negative Pell identity");
  need(subst(p,a,0)==1 && subst(2*u,a,0)==-v,"local trace and denominator");
  my(pairs=0,integral=0,periods=0);
  for(aa=2,25,for(vv=1,32,
    my(ff=aa*vv-1,w=halfword(aa,ff),hh=wordmat(w),g=hh*hh~);
    my(pp=g[1,1],dd=g[1,2],cc=g[2,2],enddigit=aa*ff^4-vv);
    need(vecmin(w)>0 && pp>=233 && dd>=0 && dd<pp,"positive six-digit Gram data");
    need(0<enddigit && enddigit<pp && (enddigit*dd+cc)%pp==0,"center representative");
    need((enddigit%2==0)==(aa%2==0 && vv%2==0),"parity of the center");
    need(hh[1,1]%2==1 && hh[1,2]%2==aa%2 && pp%2==(1+aa)%2,"parity of the word");
    pairs++;
    if(aa%2==0,
      for(step=0,1,
        my(offset=vv%2+2*step,tt=(enddigit+offset*pp)/2,mm=tt^2+ff^4+offset*dd,uu=tt*pp+dd);
        need(uu^2+1==mm*pp^2 && sqrtint(mm)==tt,"classified integer part");
        need(sqrtperiod(mm)==concat(concat(w,Vecrev(w)),[2*tt]),"period at each classified integer part");
        need((uu^3<=13^3*pp^4)==(offset==0),"size cutoff for every classified center tested");
        periods++
      )
    );
    if(enddigit%2,next);
    my(tt=enddigit/2,mm=tt^2+ff^4,uu=tt*pp+dd);
    need(tt==sqrtint(mm) && vecmax(w)<enddigit,"integer part and unique largest digit");
    need(uu^2+1==mm*pp^2 && aa^5*uu^3<2*pp^4,"prescribed-center Pell equation and relative size");
    integral++
  ));
  need(pairs==768 && integral==192 && periods==768,"row counts");
  print("Period thirteen: ",pairs," tested words, ",periods," reconstructed continued fractions and ",integral," centers meeting the relative cutoff.");
  a=2;v=32;f=a*v-1;h=wordmat(halfword(a,f));s=h*h~;
  p=s[1,1];t=(a*f^4-v)/2;m=t^2+f^4;u=t*p+s[1,2];
  need(p==1000748257485973328476121 && isprime(p),"prime denominator");
  need(m==248155291925986 && factor(m)==[2,1;38273,1;3241910641,1],"squarefree cofactor");
  need(u==15764732759397005138506267902945 && u%13==0 && u%29==27,"trace residues");
  my(unit=quadunit(quaddisc(m)));
  need(norm(unit)==-1 && trace(unit)==2*u && component(unit,3)==p,"maximal-order fundamental unit");
  print("At a=2 and v=32 the denominator is prime, the cofactor is squarefree, and the unit is fundamental in the maximal order.");
};

iferr(checkwords(),err,print(err);quit(1));
