# An unconditional mean bound for two elliptic divisibility sequences

Let $d_{n,j}$ denote the positive square root of the reduced denominator of the abscissa of $[n]P_j$ on an integral short Weierstrass equation over $\mathbf Q$. If the multiples of $(P_1,P_2)$ are Zariski dense in the product of the two elliptic curves, then
$\sum_{n\le N}\log\gcd(d_{n,1},d_{n,2})\ll_{E,P} N^{5/2}$.
We prove a uniform bound on every interval of a translated orbit, distinguishing the contributions of the equations and of the points. Every prime power is included. The proof uses interpolation through a short initial orbit segment and a bound on zeros obtained by comparing an irreducible curve with its translates.

## 1. Statement and strategy

For $j=1,2$, let
$$
  E_j:\ y^2=x^3+A_jx+B_j,\qquad
  A_j,B_j\in\mathbf Z,\quad 4A_j^3+27B_j^2\ne0 .
$$
Put $A=E_1\times E_2$. Choose $P=(P_1,P_2)\in A(\mathbf Q)$ and assume its integral multiples are Zariski dense in $A$ over $\overline{\mathbf Q}$. Both points are nontorsion. Write $O$ for the origin on each factor or on the product as appropriate. For $S_j\in E_j(\mathbf Q)\setminus\{O\}$ put
$$
       x(S_j)=a_j/d(S_j)^2\quad\text{in lowest terms},\qquad d(S_j)>0.
$$
The equation forces the denominator to be a square by comparing valuations at every prime with $v_q(x)<0$. Set $d(O)=0$, and for $S=(S_1,S_2)\ne O$ set
$$
                G(S)=\gcd(d(S_1),d(S_2)),\qquad G_n=G([n]P)\quad(n\ge1).
$$
Use the absolute logarithmic height $h$ and canonical heights normalized by $2\widehat h=h(x)+O_E(1)$. Define
$$
     H_0=1+\sum_{j=1}^2\log(2+|A_j|+|B_j|),\qquad
     h_A(S)=\sum_{j=1}^2\widehat h(S_j),\qquad h_P=h_A(P).
$$

**Theorem 1.** With absolute implied constants, uniformly in the equations and points,
$$
                 \sum_{1\le n\le N}\log G_n\ll N H_0+N^{5/2}h_P\qquad(N\ge1).
                 \tag{1}
$$
More generally, for $Q\in A(\mathbf Q)$, put $S_n=Q+[n]P$. If $I$ is any interval of $L\ge1$ consecutive integers, then
$$
            \sum_{\substack{n\in I\\ S_n\ne O}}\log G(S_n)
            \ll L H_0+\sqrt L\max_{n\in I} h_A(S_n).
            \tag{2}
$$

For example, on any progression of $L$ positive indices at most $N$, the sum of $\log G_n$ is $O(L H_0+\sqrt L N^2h_P)$. Indeed one can replace $P$ by any nonzero multiple and translate. The multiples remain dense because finitely many translates of a proper closed subset cannot cover the irreducible surface. For $0<\delta<1/2$, at most $O(N^{1/2+\delta})$ integers $n\in[N,2N]$ have $\log G_n>(H_0+h_P)n^{2-\delta}$.

The pointwise question asks for $\log G_n=o(n^2)$ for fixed data. Equation (1) gives a power saving on a set of density one and permits sparse exceptions. For the same-curve pointwise question see [Silverman, Theorem 3 and Example 2](https://arxiv.org/pdf/math/0407415#page=4). [Goel, Corollary 1.5(a)](https://hexagonmath.org/pdf/2612.01095v1#page=4) treats two curves using an announced Vojta inequality. The proof here uses no such input.

Write $n=r+m$ for every $1\le m\le M$. At a common denominator prime power of $S_n$, the abscissae of $S_r$ are congruent to those of $[m]P$. We interpolate through these $M$ abscissa pairs with one polynomial of bidegree $O(\sqrt M)$. Each nonzero evaluation on $S_r$ then bounds all the prime powers whose first index on the original subgroup exceeds $M$. The key point is that for $M$ a sufficiently small fixed fraction of the interval length, at least half the evaluations for each $n$ can be kept on intervals of comparable height. To show this we use different translation lengths for factors of different degrees.

## 2. Heights and congruences at the origin

On either curve, with $x(O)=\infty$, we use
$$
      |h(x(Q))-2\widehat h(Q)|\ll H_0,\qquad
      \widehat h([a]Q)=a^2\widehat h(Q)
      \quad(Q\in E(\overline{\mathbf Q}),\ a\in\mathbf Z).
      \tag{3}
$$
For uniformity of the first estimate, the homogeneous duplication polynomials for a curve of coefficients $A,B$ are
$$
 X^4-2AX^2Z^2-8BXZ^3+A^2Z^4,\qquad
 4Z(X^3+AXZ^2+BZ^3).
$$
They have no common projective zero, by nonsingularity. Their coefficients and the entries of the adjugate of their Sylvester matrix have log size $O(H_0)$. The resulting identities for the two seventh powers times the resultant bound the local output norm below in terms of the fourth power of the input norm. Summing with the product formula for the nonzero resultant, and using the direct upper estimate, gives $|h(x(2Q))-4h(x(Q))|\ll H_0$. Telescope. For the canonical height and its quadraticity see [Silverman, VIII.9.3](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf).

At a prime $q$, use $v_q(q)=1$. On a minimal or nonminimal integral short equation, the formal parameter $t=-x/y$ at the origin has
$$
     x=t^{-2}+O(t^2),\qquad y=-x/t
$$
with integral series coefficients. A point of negative abscissa valuation has depth $v_q(t)=-v_q(x)/2$. The origin has infinite depth. The integral formal group law shows that the points of depth at least $w$ form a subgroup for every integer $w\ge1$. These facts about the origin hold also at bad primes, including 2 and 3 [Silverman, IV, §§1–3, especially Example 3.1.3](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf).

**Lemma 2.** If $n=r+m,\ m\ge1,\ S_n\ne O$ and $q^w\mid G(S_n)$ for $w\ge1$, the two abscissae of $S_r$ in $\mathbf{P}^1$ are congruent modulo $q^w$ to those of $[m]P$.

**Proof.** We have $S_r=-[m]P+S_n$, with both coordinates of $S_n$ of depth at least $w$. The abscissa is invariant under negation. On either curve, translation by a formal point $V$ of depth at least $w$ preserves the abscissa modulo $q^w$. Inside the formal group use $1/x$, an integral power series in the parameter, and the formal group law. Otherwise the point $S$ has integral affine coordinates $x,y$. With $t=t(V)$ and $x_V=x(V)$, the slope of the line is
$$
      -\frac1t\frac{1+yt/x_V}{1-x/x_V}
                    =-\frac1t(1+xt^2+O(t^3)).
$$
Squaring and subtracting $x_V+x$ gives $x(S+V)=x+O(t)$ with integral error coefficients. The case $V=O$ is immediate.

For each prime power $q^w,\ w\ge1$, let $a(q,w)$ be the least positive $n$ with $q^w\mid G_n$, or $\infty$ if there is none. Including zero, the indices where $[n]P$ has depth at least $w$ on both curves form a subgroup of $\mathbf Z$. Consequently the positive indices are exactly the multiples of $a(q,w)$ when finite. On the translated orbit, two visits to this depth have difference in the same subgroup. Put
$$
  \lambda(a)=\sum_{q,w:\ a(q,w)=a}\log q\quad(a\ge1).
$$
Thus
$$
       \log G_n=\sum_{a\mid n}\lambda(a),\qquad
       \log G(S)\ll H_0+h_A(S)\quad(S\ne O).
       \tag{4}
$$
The bound follows from (3) by using either nonzero component of $S$.

## 3. One polynomial for a segment of multiples

For an integer $M\ge1$ set $D=\lceil 2\sqrt M\rceil$. Use homogeneous coordinates in lowest terms on $\mathbf{P}^1$, including $(1:0)$ at infinity.

**Lemma 3.** There is a nonzero polynomial $F$ over $\mathbf Z$, homogeneous of degree $D$ separately in each pair of projective coordinates on $\mathbf{P}^1\times\mathbf{P}^1$, vanishing at the abscissa pairs of all $[m]P,\ 1\le m\le M$, and satisfying
$$
                       \log\|F\|_\infty\ll D(H_0+M^2h_P).
                       \tag{5}
$$
Here the norm is the largest absolute coefficient.

**Proof.** Use all $J=(D+1)^2$ monomials. Each of the $M$ integral evaluation rows has entries of absolute value at most $B=\exp(O(D(H_0+M^2h_P)))$ by (3), with $B\ge1$. Vectors with $J$ integer coordinates in $[0,T]$, where $T=\lceil4JB\rceil$, give at most $(2JBT+1)^M\le T^{2M}$ evaluation vectors. Since $J>2M$, two inputs coincide there and their nonzero difference suffices.

Evaluate $F$ on the abscissae of $S_r$ in primitive integral coordinates to obtain the integer $W_r$. When $W_r\ne0$,
$$
 \log |W_r|\ll D(H_0+M^2h_P+h_A(S_r)),\qquad
 G(S_{r+m})\mid W_r\quad(1\le m\le M,\ S_{r+m}\ne O).
 \tag{6}
$$
The first assertion follows from (3), (5) and the monomial count. For the second, apply Lemma 2 at each prime power. Primitive projective coordinates at $q$ can be matched up to a unit modulo the indicated power.

## 4. How often can evaluation give zero?

The following estimate is uniform in the translate $Q$. Let $J_0$ be any interval of $M$ consecutive integers and suppose
$$
                  h_A(S_r)\ge V\ge c_0H_0\qquad (r\in J_0),
                  \tag{7}
$$
with $c_0$ sufficiently large and absolute.

**Lemma 4.** If $F$ is as in Lemma 3, for any real $K\ge1$ one has
$$
 \#\{r\in J_0:W_r=0\}
 \ll \frac M K+ KD+
      \frac{K D^2(H_0+M^2 h_P)+K^3D^4 h_P}{V}.
 \tag{8}
$$
The implied constant is independent of $K$.

**Proof.** Dehomogenize and factor over $\overline{\mathbf Q}$. For each distinct nonconstant irreducible factor $f$ let $d=d_f$ denote its total degree and $h(f)$ its absolute projective coefficient height. Then
$$
           \sum_f d_f\le 2D,\qquad
           \sum_f h(f)\le\log\|F\|_\infty+O(D).
           \tag{9}
$$
At finite places the coefficient maximum is multiplicative by reduction. At infinite places, for total degree $d$ the log maximum differs from the logarithmic Mahler measure by $O(d)$. Indeed the one-variable coefficient bound follows by factoring and taking the product of $\max(1,|\rho|)$ over the roots, with the appropriate leading coefficient. Apply this bound in one variable, integrate its logarithm in the other, and apply the one-variable bound again. The reverse bound follows by the triangle inequality. Mahler measure is additive on products. Sum at all places, initially counting factors with multiplicities, then use nonnegativity of projective height.

Each abscissa of $S_r$ assumes a given value at most twice, by nontorsion of the corresponding $P_j$. Hence univariate factors contribute $O(D)$ zeros. For a factor depending on both variables, let $l\ge1$ and write $R_j=[l]P_j=(u_j,v_j)$. On one curve, with the subscripts suppressed, the translation formula is
$$
       x((X,Y)+R)=
          \frac{(X+u)(Xu+A)+2B-2vY}{(X-u)^2}.
          \tag{10}
$$
It follows from the addition law and the two curve equations.

Substitute the two expressions (10) in $f$ and clear the two denominators to the respective degrees. Take the product over the four sign choices of $Y_1,Y_2$ and replace $Y_j^2$ by $X_j^3+A_jX_j+B_j$. The result is a nonzero polynomial $J_l(X_1,X_2)$ with
$$
       \deg J_l\ll d,\qquad
       h(J_l)\ll h(f)+d(H_0+l^2 h_P).
       \tag{11}
$$
It is nonzero because translations followed by the two abscissa maps are dominant. For (11), the heights of $u_j,v_j$ are $O(H_0+l^2 h_P)$ by (3) and the equations. At each place the substituted polynomial is bounded coefficientwise using one coefficient of $f$ and $O(d)$ factors of the local maxima for $1,A_j,B_j,u_j,v_j$. The fourfold product multiplies these exponents by at most four. The expansion at an infinite place has an extra factor $\exp(O(d))$ by the binomial theorem and the polynomial number of monomials of $f$. Summing gives (11).

There are at most sixteen positive $l$ with $f\mid J_l$. Indeed the inverse image of the curve $f=0$ under $x\times x$ has at most four irreducible components dominating it, since this map is finite of degree four. If $f\mid J_l$, at the generic point none of the denominators in (10) vanishes, and one of the four factors must vanish identically on a component. Changing signs permutes the components. Thus translation by $[l]P$ takes some component to some component. Each ordered pair allows at most one $l$. Otherwise a component would be stable under translation by a nonzero multiple of $P$, whose cyclic subgroup is Zariski dense. Density here follows also for every nonzero multiple because the original orbit is a finite union of translates of that subgroup and the surface is irreducible.

Before counting pairs, discard all $r$ where either coordinate is $O$ or has the abscissa of $[l]P_j$ for any $1\le l\le\lceil KD\rceil$. This removes $O(KD)$ indices in total, independently of $f$. In the remaining set, let $r,r+l\in J_0$ both give zeros of $f$, for $l$ outside its exceptional list and at most $\lceil KD\rceil$. The denominators in (10) are nonzero and the abscissa pair of $S_r$ solves $f=J_l=0$.

Eliminating each variable in turn gives two nonzero resultants by coprimality. Each has degree $O(d^2)$ and projective coefficient height
$$
                        \ll d h(f)+d^2(H_0+l^2 h_P)
$$
by (11) and the Sylvester determinant. There are $O(d)$ rows with degrees $O(d)$, and the extra log cost $O(d\log(2d))$ at infinity fits this bound. For a univariate polynomial of degree $k$, the *sum* of the heights of its roots with multiplicities is at most its projective coefficient height plus $\log(k+1)$, by the finite-place Gauss norms and the archimedean Mahler measure. Each possible abscissa occurs at most twice. By (3) and (7), the sum of the two abscissa heights at each index is at least $V$ for $c_0$ sufficiently large. The number of such pairs for this $f,l$ is therefore
$$
                         \ll \frac{d h(f)+d^2(H_0+l^2 h_P)}{V}.
                         \tag{12}
$$

Set $L_f=\lceil KD/d\rceil$. Partition $J_0$ into at most $1+M/L_f$ intervals of length at most $L_f$. In each such interval every zero of $f$ after the first seventeen gives a distinct pair counted in (12), since its differences from seventeen earlier zeros cannot all belong to the exceptional list. Thus the number of retained zeros of $f$ is
$$
 \ll 1+\frac{M}{L_f}
       +\frac{L_f d h(f)+L_f d^2 H_0+L_f^3 d^2 h_P}{V}.
$$
As $KD/d\le L_f\le 3KD/d$, summing and using (9) gives
$$
 \ll D+\frac M K
       +\frac{KD\sum_f h(f)+K D^2 H_0
                       +K^3D^3 h_P\sum_f 1/d_f}{V}.
$$
Equation (8) follows from (5), $\sum_f 1/d_f\le 2D$, and the initial discarded indices.

## 5. Counting first indices and all their multiples

We first prove a bound for the contribution of levels with first index larger than the shift length. This works also for an infinite first index on the translated orbit, by which we mean a depth that is visited there but never at a positive index on the original subgroup.

**Lemma 5.** Let $I$ have length $L$. Suppose there is a number $V$ such that
$$
    V\le h_A(S_{n-m})\le100V\qquad(n\in I,\ 0\le m\le \lfloor L/8\rfloor),
    \qquad L^2h_P\le 16V,\quad V\ge C H_0 .
    \tag{13}
$$
For a sufficiently large absolute $C$ and a sufficiently small fixed absolute $\alpha>0$, put $M=\lfloor\alpha L\rfloor$. Then
$$
  \sum_{n\in I}\ \sum_{\substack{q^w\mid G(S_n),\, w\ge1\\ a(q,w)>M}}\log q
                               \ll \sqrt L\, V.
  \tag{14}
$$

**Proof.** Condition (13) excludes $S_n=O$ on this interval. For $L$ bounded in terms of the absolute constants use (4). Otherwise take the polynomial in Lemma 3. For fixed $n$, apply (8) to the $M$ indices $r=n-m,\ 1\le m\le M$, with $\alpha\le1/8$. Since $D\asymp\sqrt M$, the fraction of zeros is
$$
      \ll 1/K+K/\sqrt M+K/C+K\alpha^2+K^3 M/L^2 .
$$
Choose $K$ large, then $C$ large, then $\alpha$ small, and finally $L$ large enough to make this fraction at most $1/2$. Thus every $n$ has at least $M/2$ nonzero evaluations.

For fixed $r$ with $W_r\ne0$, each level $q^w$ counted in (14) occurs at most once among the $n=r+m$ under consideration. Otherwise the difference of indices would give a positive visit at most $M-1$ on the original subgroup. Each occurrence forces $q^w\mid W_r$ by (6). Hence at each $q$ there are at most $v_q(W_r)$ counted levels, even if some lower levels have been excluded. Summing over the at most $L+M$ indices $r$, we obtain
$$
      \frac M2\sum_{n\in I}\ \sum_{\substack{q^w\mid G(S_n),\,w\ge1\\ a(q,w)>M}}
                      \log q
       \le \sum_{r:\,W_r\ne0}\log|W_r|\ll L D V,
$$
where the last sum is restricted to that range. This proves (14).

Take $Q=O$ and $I=[X,2X)$ for a positive integer $X$. If $X^2 h_P\ge 2 C H_0$, condition (13) holds with $V=X^2 h_P/2$. Each $n\in I$ is greater than $M$, so (14) bounds its first contributions in aggregate:
$$
                  \sum_{X\le n<2X}\lambda(n)\ll X^{5/2}h_P.
                  \tag{15}
$$
Let $T$ be the smallest power of two satisfying this lower threshold on $X$. In case $T>1$, put $Y=\min(N,T-1)$ for an integer $N\ge1$. Then $Y^2h_P\le T^2h_P<8C H_0$, and by (4)
$$
 \sum_{a\le Y}\frac{\lambda(a)}a
       \le \frac2Y\sum_{a\le Y}\lfloor Y/a\rfloor\lambda(a)
       =\frac2Y\sum_{n\le Y}\log G_n\ll H_0 .
$$
If $T=1$ this initial range is empty. Sum (15) over powers of two $X$ between $T$ and $N$, dividing each bound by $X$. We get
$$
           \sum_{a\le N}\frac{\lambda(a)}a\ll H_0+N^{3/2}h_P .
           \tag{16}
$$
Multiplying by $N$ and using (4) proves (1).

## 6. Intervals on translates

Under (13), the sum of the omitted levels with $a(q,w)\le M$ is at most
$$
      \sum_{a\le M}(1+L/a)\lambda(a)
               \ll L(H_0+M^{3/2}h_P)\ll L H_0+\sqrt L\,V,
$$
by the subgroup property and (16). Together with (14) this gives (2) under (13). If $V<C H_0$ but the other bounds in (13) hold, the direct estimate (4) suffices.

For a general interval, quadraticity and positivity of the canonical height give
$$
                 h_A(S_n)=h_P(n-t)^2+B,\qquad t\in\mathbf R,\quad B\ge0.
$$
Indeed the form on $Q,P$ is nonnegative on rational linear combinations by clearing denominators, and hence on real ones. Handle the at most two indices with $|n-t|<1$ directly. On each side of $t$, split the remaining indices by
$R\le |n-t|<2R$, for powers of two $R\ge1$. Each nonempty piece is an interval of length $L_R\le R$. For all shifts $0\le m\le L_R/8$ in (13) the distances remain between $7R/8$ and $3R$. Thus one can take $V=(h_P R^2+B)/2$ in the preceding estimates. The cost of this piece is
$$
                  \ll L_R H_0+\sqrt{L_R}(h_P R^2+B).
$$
The terms with $R\le L$ have $\sum_R\sqrt{L_R}\ll\sqrt L$ by a geometric series, and on each side at most two intervals with $R>L$ can be met. On every nonempty piece $h_P R^2+B\le\max_{n\in I} h_A(S_n)$. Summation proves (2).

## 7. An example and the limits of the method

Consider the two equations $y^2=x^3+D_j^2x$ with distinct positive squarefree $D_j$. For nontorsion rational $P_j$ the density hypothesis holds. Indeed untwisting maps the points to
$$
           R_j=\left(x(P_j)/D_j,\ y(P_j)/(D_j\sqrt{D_j})\right)
           \quad\text{on}\quad y^2=x^3+x.
$$
There is a Galois element fixing one $R_j$ and negating the other, since the positive squarefree kernels differ. The Zariski closure of the subgroup generated by the pair is a closed subgroup. If it is proper, its identity component is a curve mapping onto both elliptic factors by isogenies. All endomorphisms of $y^2=x^3+x$ are defined over $\mathbf Q(i)$, since the endomorphism ring contains $\mathbf Z[i]$ via $[i](x,y)=(-x,iy)$ and hence equals this maximal order [Silverman, III.9.4](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf). Composing the dual of the first projection with the second therefore gives a relation $[a]R_2=\phi(R_1)$ modulo torsion with $a>0$ and $\phi$ a nonzero Gaussian endomorphism. But the Galois element can be chosen over $\mathbf Q(i)$, as a positive rational nonsquare stays nonsquare there. The relation then contradicts nontorsion.

**A quartic application.**
Start with coprime odd $r>s>0$ and write $r^4+s^4=D h^2$ with $D$ squarefree. On the curve $E_D:y^2=x^3+D^2x$ take
$$
           P=(D r^2/s^2,D^2 r h/s^3).
$$
For positive odd $n$, write $x([n]P)/D$ as the square of a reduced fraction, sorting its positive numerator and denominator after taking the square root as $r_n>s_n$. Then
$$
      r_n^4+s_n^4=D h_n^2,\qquad
      B_n=r_ns_n(r_n^2-s_n^2)/4,\qquad B_n h_n\mid d([4n]P).
      \tag{17}
$$
Hence for two seeds with distinct kernels $D_1,D_2$, on any progression of $L$ positive odd indices at most $N$,
$$
  \sum_n \log\gcd(B_{n,1}h_{n,1},B_{n,2}h_{n,2})
          \ll \sqrt L\, N^2 \log(r_{1,1}r_{1,2}).
          \tag{18}
$$
All prime powers are included, even when a prime divides a linear factor for one seed and $h_n$ for the other. The estimate concerns factors shared between orbits. It does not bound the repeated powers within one orbit required for integer $abc$.

Here are the details. On normalized abscissae $a/b>0$ in lowest terms, doubling has homogeneous coordinates
$$
                       ((a^2-b^2)^2,4ab(a^2+b^2)).
$$
Their maximum is at least $\max(a,b)^4/2$, by separating the ratio of the smaller to the larger at $1/2$. Their gcd divides eight, by coprimality at odd primes and direct inspection at two. Thus the maximum after reduction grows strictly from the initial $r^2\ge9$. The point is nontorsion. All positive multiples have positive abscissa. The abscissa of an odd multiple has squareclass $D$, since the three abscissae cut out by any nonvertical line have product equal to the square of its intercept. Apply this to successive additions of $P$, starting with its tangent, for which the abscissae are nonzero. Substitution gives the squareclass assertion on the quartic sum in (17), and $h_n$ is integral by squarefreeness of $D$. The two entries are odd since $D$ is even. Equality of entries would give normalized abscissa one and hence torsion.

For a pair $r,s$ at any such index set
$$
   A'=r^4-s^4,\quad M'=4r^2s^2(r^4+s^4),\quad T'=r^8+6r^4s^4+s^8 .
$$
Then $(A')^4+(M')^2=(T')^2$. Normalized doubling is invariant under reciprocation, and its first output is $(A')^2/M'$. A second doubling gives
$$
        x([4n]P)=\left(\frac{(A')^4-(M')^2}{4rsA'h_n T'}\right)^2 .
$$
No odd prime cancels. Indeed $A',M'$ are coprime away from two, every odd prime of $rsA'h_n$ divides one of them, and a common odd divisor of $T'$ and the numerator would divide both. At two we have $v_2(A')\ge4,\ v_2(M')=v_2(T')=3$, so the numerator has valuation six. This gives
$$
        d([4n]P)=B_n h_n\,(r_n^2+s_n^2)
                   (r_n^8+6r_n^4s_n^4+s_n^8)/4.
$$
The remaining factor after $B_nh_n$ is integral. Now apply the progression bound, using $H_0+h_P\ll\log(r_{1,1}r_{1,2})$ from $D_j\le 2r_{1,j}^4$ and (3). This proves (18).

**The role of density.} On a single fixed equation with $P_1=P_2$ nontorsion, the gcd is the entire denominator. A positive proportion of multiples stay in a compact set away from the pole, so (3) gives $\log G_n=n^2\widehat h(P_1)+O_{E,P**(1)$ for these indices. To see the proportion, the real orbit closure is a compact group and translates of a small relatively open neighborhood of $P_1$ away from the pole by integer multiples cover it. Take a finite subcover. This gives bounded gaps between visits.

The saving in (2) comes from using one nonzero evaluation for many possible indices in (14). At length one it reduces to the individual height estimate.

## 8. Verification

[EllipticMean.lean](../lean/EllipticMean.lean) checks the finite comparisons. These include the subgroup implication for strong divisibility, uniqueness of a visit past the cutoff on an arbitrary translate, the numerator in (10), counting zeros in blocks with an exceptional list of shifts, summing over levels and nonzero evaluations in (14), both floor comparisons for (16), and the small-level comparison in §6. It also checks the polynomial identity for (17) and the transfer from its denominator formula. The height estimates, formal group input, interpolation, resultant bound and asymptotic arguments are written proofs.

[Exact controls](../scripts/mean_elliptic_gcd.py) check 62,410 instances of strong divisibility and 27,360 projective congruences, including bad primes 2 and 3 on integral nonminimal equations. They build integral polynomials from 132 evaluation rows. Of 3,700 evaluations on translated orbits, 549 vanish. At 2,374 nonzero evaluations the product of contributions from levels past the cutoff is greater than one and divides the evaluation. The 24,288 local tests include 893 cases where one abscissa is infinite. There are also 61,440 finite tests of the block count and 128 exact quartic denominator checks. These are checks of finite identities and divisibilities.

The quartic criterion for integer $abc$ is in [Note 15](15-integer-abc-and-finite-exceptions.md). Its inequality concerns individual orbits and now follows from [Note 00](00-effective-abc.md). Equation (18) compares two orbits.
