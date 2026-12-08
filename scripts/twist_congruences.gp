\\ Exact full-level congruence exponents for five pairs of rational newforms.
check_pair(N, model, expected) = {
  my(space = mfinit([N,2],1), dim = mfdim(space), bound = mfsturm([N,2]));
  my(basis = mfbasis(space), fourier = matrix(bound,dim));
  for(j=1,dim,
    my(coeffs = mfcoefs(basis[j],bound));
    for(n=1,bound, fourier[n,j] = coeffs[n+1])
  );
  if(denominator(fourier)!=1 || matrank(fourier)!=dim, error("Fourier basis"));
  \\ Intersect the rational column space with Z^bound. Sturm then gives all integral forms.
  my(lattice = matrixqz(fourier,-2), change = matinverseimage(fourier,lattice));
  if(fourier*change != lattice, error("saturation coordinates"));
  my(E = ellinit(model));
  for(twist=0,1,
    my(F = if(twist,elltwist(E,5),E), coeffs = ellan(F,bound)~);
    my(target = matinverseimage(fourier,coeffs), identity = matid(dim));
    if(ellglobalred(F)[1]!=N || fourier*target!=coeffs, error("target"));
    my(dual = identity, used = List());
    forprime(p=2,bound, if(N%p,
      my(diff = mfheckemat(space,p) - ellap(F,p)*identity);
      if(diff*target != 0*target, error("Hecke eigenvalue"));
      dual = dual*matker(diff~*dual);
      listput(used,p);
      if(matsize(dual)[2]==1,break)
    ));
    my(scale = (dual~*target)[1]);
    if(matsize(dual)[2]!=1 || scale==0, error("dual eigenspace"));
    \\ This functional sends target to 1 and kills all other good-Hecke eigenspaces.
    my(row = dual~*change/scale, eta = denominator(row));
    if(eta!=expected, error("incorrect projector denominator at level ",N));
    printf("N=%d twist=%d dim=%d Sturm=%d Hecke=%Ps eta=%d\n",N,twist,dim,bound,Vec(used),eta);
  );
};
check_pair(400,[0,-1,0,-3,2],160);
check_pair(450,[1,-1,0,-27,81],320);
check_pair(550,[1,-1,1,-15,87],880);
check_pair(575,[0,1,1,-18,24],280);
check_pair(700,[0,0,0,-40,100],720);
