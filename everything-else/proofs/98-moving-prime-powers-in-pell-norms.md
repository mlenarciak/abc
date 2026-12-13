# Moving prime powers in primitive Pell norms

## 1. Statement

Let $n\to\infty$, $U=13\cdot29^n$, $u=\log U$, $g^2m=U^2+1$, where $g$ is any positive integer. Work in $\mathcal O=\mathbf Z[\sqrt m]$ with its unit $\varepsilon=U+g\sqrt m$ of norm minus one. Fix $\delta>0$ and a finite set $S$ of rational primes containing 13 and 29. Write $[b]_S=\prod_{q\in S} q^{v_q(b)}$ for the part of a nonzero integer supported on $S$.

Take positive coprime integers $r,s$ with $1<A=|r^2-ms^2|\le U^{1-\delta}$ and $0<s<g$. This includes every primitive norm in this size range after balancing, except when the balanced representative has a zero coordinate. Indeed one can multiply by a power of $\varepsilon$ so that both real conjugates have absolute value at most $\sqrt{A\varepsilon}$. Primitivity persists by the determinant $-1$ change of coordinates, and taking absolute values of the coordinates gives $s/g\le\sqrt{2A/U}<1$ eventually. The excluded case $r=0$ gives $A=m$. Put
$$
  G=\gcd(A,m)=\gcd(r^2,m),\quad A_0=A/G,\quad
  e=\gcd(g,s),\quad h=g/e,\quad
  \mathcal E=\frac{A_0}{[A_0]_{\{29\}}\,[A_0]_{S\setminus\{29\}}^{1/2}\,[rs]_S}.
$$
The two gcds agree by the norm equation. For a positive integer $k$ write $\operatorname{sf}(k)$ for its squarefree part, the product of primes with odd exponent.

**Theorem 1.** Uniformly over these choices, with an ineffective error,
$$
  \log\mathcal E\ \ge\
    \frac{\log^2(e^2 m/G)+\log^2 \operatorname{sf}(G)}{4u}-o(u).
   \tag{1}
$$
The estimate charges every prime in $G$ including primes varying with the input. It removes the 29-part of $A_0$ completely, gives half weight to its other fixed primes, and retains the saving in the two coordinates.

There is a stronger form distinguishing how much of each prime power remains in three particular integers. Write
$$
  C=h^2G,\qquad
  B_1=e^2m/G,\qquad B_2=r^2/G,\qquad B_3=A/G.
$$
The three $B_i$ are pairwise coprime. For instance a prime dividing $e$ divides $s$ and hence neither $r$ nor $A$. All other assertions follow from $r^2-ms^2=\pm A$ and $\gcd(r,s)=1$. For any positive integers $C,B$ define
$$
 \mathcal M(C,B)=\sum_{q,q'} \min\big(v_q(C)v_{q'}(B),v_{q'}(C)v_q(B)\big)
                                      \log q\,\log q'
$$
over ordered pairs of primes including the diagonal.

**Theorem 2.** Under the same hypotheses,
$$
  \boxed{\quad\log\mathcal E\ \ge\
        \frac{\log^2 B_1+\sum_{j=1}^3\mathcal M(C,B_j)}{4u}-o(u).\quad}
        \tag{2}
$$
In particular each $\mathcal M(C,B_j)$ is at least $\log^2\gcd(C,B_j)$, by taking the product of the two separate minima. If $v_q(G)$ is odd then $v_q(r^2)>v_q(G)$, hence $\operatorname{sf}(G)\mid\gcd(C,B_2)$. This proves (1) from (2). Large powers shared with $B_1$ or $B_3$ can add to this estimate even when $G$ is a square.

For example, set $t_0=(\log m)/(2u)$ and suppose $t_0\le1/4+o(1)$. For every primitive norm $1<A\le 2\sqrt m$ with the coordinates satisfying $r>0,\ 0<s<g$, either initially or after balancing,
$$
 \frac{\log\mathcal E}{u}
       \ge (1-\sqrt{1-t_0})^2-o(1).
       \tag{3}
$$
If $m$ is squarefree the right side improves to $1-\sqrt{1-t_0^2}-o(1)$. Indeed write $x=(\log A_0)/u$. Then $\log G/u\le t_0-x+o(1)$. Equation (1) gives $x\ge(\log\mathcal E)/u\ge(t_0+x)^2/4-o(1)$. The smaller root is $(1-\sqrt{1-t_0})^2$, and substituting this back gives (3). When $G$ is squarefree, minimizing the sum of squares in (1) over $0\le\log G/u\le t_0-x+o(1)$ gives $(t_0^2+x^2)/2-o(1)$ in place of $(t_0+x)^2/4-o(1)$. The smaller root is then $1-\sqrt{1-t_0^2}$.

At the benchmark boundary $g=p,\ \log p/u\to3/4$, $t_0\to1/4$, these exponents are $0.017949\ldots$ and $0.031754\ldots$ respectively. With $G=U^{o(1)}$ the exponent is at least $1/16-o(1)$. The bound (3) applies to every proper continued-fraction norm before $U/p$. The stronger bounds require their respective hypotheses on $G$ or $m$. For the range of these convergents see [Note 87](87-primitive-norm-gap.md). It gives necessary conditions on a hit. It does not show that one of those norms must violate them.

## 2. Coordinates and exclusion of fixed curves

Put
$$
 c=s/e,\quad a=Uc-hr,\quad X=a/c .
$$
We have $r<2U$ eventually, and $0<c<h$, $(c,h)=(c,r)=1$, $(a,c)=1$ and $a\ne0$. We have $h^2\mid U^2+1$ and $h\mid a-Uc$. Also
$$
 1\le |ac|=\frac{c|U^2c^2-h^2r^2|}{Uc+hr}\le \frac{h^2(A+1)}{U},       \tag{4}
$$
using $(hr)^2-(U^2+1)c^2=\pm h^2 A$. Thus $h\ge U^{\delta/2-o(1)}$, $|ac|\le U^{2-\delta+o(1)}$.

No fixed nonzero polynomial in $U,X$ vanishes along an infinite sequence of such rows. Here and below a fixed polynomial can have algebraic coefficients. Suppose otherwise and pass to an irreducible curve with infinitely many points. On its smooth projective normalization over a fixed number field, the first coordinate $Z$ is nonconstant, and $Z+1/Z$ assumes values integral outside a fixed finite set of places. By [Siegel's theorem, Javanpeykar Theorem 4.6.4](https://www.math.u-bordeaux.fr/~ybilu/algant/documents/PhD_theses/Javanpeykar.pdf#page=97), the curve has genus zero and $Z$ has at most two geometric zeros and poles in total. Over a finite extension it follows that $Z=c_0 V^d$, $X=R(V)$ in a rational parameter $V$, with $d>0$.

Restrict to $n\equiv r_0\bmod d$, $0\le r_0<d$, and write $z=29^{(n-r_0)/d}$, $C_*=13\cdot29^{r_0}$. Then $U=C_* z^d$, and after fixing one of finitely many constants $\xi$, we have $V=\xi z$. Thus $X/U$ is given by a rational function of $z$ with rational coefficients, since all its conjugates agree at infinitely many rational arguments. Write it as $z^j F(z)/G(z)$, $j\in\mathbf Z$, with $F,G$ coprime over $\mathbf Q$, integral and nonzero at zero. The gcd of the integer values of $F,G$ divides a fixed integer by Bézout. The 29-valuations of the two values are eventually those of the respective constant terms. Thus the product of the numerator and denominator of $X/U$, reduced and stripped of 29, is $z^{\deg F+\deg G+o(1)}$ in absolute value. By (4) it is at most $13|ac|$, so $\deg F+\deg G<2d$.

Since $z$ and $cU$ are units modulo $h$ and $X/U\equiv1\bmod h$, the values of $1+C_*^2 z^{2d}$ and $z^j F(z)-G(z)$ are divisible by $h$, with negative exponents cleared. Thus the polynomials have a common factor by Bézout and $h\to\infty$. The first is irreducible over $\mathbf Q$. Its reciprocal polynomial is the product over the Gaussian rationals of conjugate binomials $z^d\pm C_*i$, each Eisenstein at a prime above 13. Reduce $z^j F(z)=G(z)$ modulo this first polynomial using $z^{2d}=-C_*^{-2}$. Write $j=2dk+j_0$, $0\le j_0<2d$. Distinct powers of each polynomial remain distinct after the reduction. If $j_0>0$, the nonzero constant terms require $j_0\le\deg G$ and $2d-j_0\le\deg F$, impossible. Otherwise $F/G=(-C_*^2)^k$ and $X=U(-U^2)^k$. Negative $k$ contradicts $c<h\le U$, positive $k$ contradicts (4), and zero $k$ gives $r=0$.

### A uniform fixed-prime estimate

We use [Schlickewei's integer Subspace Theorem, Bilu Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5). For any fixed $q\ne29$, every nonzero polynomial $P_n\in\mathbf Q[Z]$ of bounded degree with coefficients of logarithmic height $o(u)$ satisfies
$$
              v_q(P_n(U))\log q=o(u).                             \tag{5}
$$
Denominators contribute $o(u)$, so clear them and fix the monomial support on a subsequence. In a one-term polynomial, the assertion follows immediately. Otherwise use the vector of nonzero summands $a_j U^j$, coordinate forms at infinity, 29 and 13, and at $q$ replace a single coordinate by the sum of all the coordinates, combining with the 13 step if $q=13$. The product of all absolute values is at most $\exp(o(u))|P_n(U)|_q$, since $U$ is a unit outside 13 and 29 and $v_q(U)=O(1)$. A failure would give a fixed linear dependence along a subsequence. A highest power of $U$ dominates the other nonzero terms, which is impossible. In particular $\log[U^2+1]_S=o(u)$, since 29 divides no such value.

## 3. Simultaneous conditions at moving primes

Write $z=1+Z^2,\ y=Y-Z,\ H=y^2-z=Y^2-2ZY-1$. The three evaluations satisfy
$$
  z(U)=CB_1,\qquad (a-Uc)^2=CB_2,\qquad
       |c^2H(U,X)|=CB_3.
       \tag{6}
$$
For $q\mid C$ we have $q\nmid c$, since $q\mid a-Uc$ and $(a,c)=1$. Define normalized masses
$$
       a_q=\frac{v_q(C)\log q}{2u},\quad
       b_{jq}=\frac{v_q(B_j)\log q}{u},\quad
       \sigma=\sum_{q\mid C}a_q=\frac{\log C}{2u},\quad
       E_j=\sum_{q,q'\mid C}\min(a_q b_{jq'},a_{q'} b_{jq}).
$$
Here and below sums indexed by $q,q'\mid C$ are over prime divisors. Thus $E_j=\mathcal M(C,B_j)/(2u^2)$. The total masses are bounded absolutely, by (4), (6) and $r<2U$. We have $\sigma\le1+o(1)$.

### A finite optimization

Fix $j$ and for the moment suppress this subscript. Put $\rho_q=b_q/a_q$. List the distinct positive values as $0<t_1<\cdots<t_k$, set $t_0=0$ locally, and write
$$
  d_i=t_i-t_{i-1},\qquad A_i=\sum_{\rho_q\ge t_i}a_q,
  \qquad
  \Delta_q=\tfrac12\sum_{t_i\le\rho_q}d_i A_i,\qquad
  P(x)=\sum_i d_i\max(A_i/2-x,0).
$$
Use empty sums for $k=0$. Since $\min(\rho_q,\rho_{q'})$ is the sum of the increments common to both, we have
$$
   E=\sum_i d_i A_i^2,\qquad
   \sum_q a_q\Delta_q=E/2,\qquad
   P(x)+\rho_q x\ge\Delta_q \quad(x\ge0).
   \tag{7}
$$
The last inequality follows by keeping only the summands for $t_i\le\rho_q$. The function $P$ is nonincreasing, vanishes beyond $\sigma/2$, and $P(0)=\tfrac12\sum_q b_q=O(1)$. Integrating the individual triangles gives $\int_0^\infty P(x)\,dx=E/8$. In fact for each positive integer $D$,
$$
                \sum_{i\ge0}P(i/D)\le P(0)+D E/8 .
$$
This follows also by telescoping the differences of successive squares of the positive parts. These estimates are independent of the number of slopes. Restore the subscript $j$.

### The polynomial space

Fix a large integer $D$ and let $B=D^3$. Use polynomials of bidegree at most $(B,D)$ in $Z,Y$. Every such polynomial has a unique finite expansion in the monomials
$$
       z^i Z^\nu y^l,\quad i,l\ge0,\quad \nu=0,1,
$$
by reducing powers of $Z^2=z-1$ after the change of variable $Y=y+Z$. There is also a unique expansion in $H^i Z^\nu y^l$ by using $z=y^2-H$. First impose that the coefficients at $2i+l<D\sigma$ vanish. The two expansions give the same condition since the substitution is homogeneous in weights $2,1$.

For each $j$, impose further zero coefficients among $2i+l\ge D\sigma$ as follows.

| $j$ | Expansion | Extra vanishing when |
|---:|---|---|
| 1 | $z^i Z^\nu y^l$ | $2i+l<D(\sigma+P_1(i/D))$ |
| 2 | $z^i Z^\nu y^l$ | $2i+l<D(\sigma+P_2(l/(2D)))$ |
| 3 | $H^i Z^\nu y^l$ | $2i+l<D(\sigma+P_3(i/D))$ |

Of the three $b_{jq}$ at most one is positive for each prime $q\mid C$. If it is the first or third, the local valuation of an allowed term, multiplied by $\log q/u$, is at least $a_q(2i+l)+b_{jq}i$ using the respective expansion. For the second it is at least $a_q(2i+l)+b_{2q}l/2$. These inequalities use (6) and $q\nmid c$. Therefore in all cases
$$
   v_q(P(U,X))\ge \frac{D v_q(C)}{2}
                    \left(\sigma+\sum_j\Delta_{jq}\right)
$$
for every polynomial $P$ of the resulting space with integral coefficients. The expansions are integral by the indicated substitutions. Let $M_q$ be the ceiling of this right side and $Q=\prod_{q\mid C}q^{M_q}$. Thus
$$
  Q\mid c^D P(U,X),\qquad
  \log Q\ge Du\left(\sigma^2+\tfrac12\sum_j E_j\right).
       \tag{8}
$$
The right side inside the divisibility is an integer because the original $Y$-degree is at most $D$.

Let $N=(B+1)(D+1)$, and let $M$ be the codimension of the polynomial space. The first set of conditions costs at most $D^2\sigma^2/2+O(D)$, by counting the triangle with both choices of $\nu$. For each of the first and third extra sets, fix $i$ and count at most $DP_j(i/D)+1$ additional $l$'s per $\nu$, with no contribution for $i>D\sigma/2$. For the second, fix $l$ and count at most $DP_2(l/(2D))/2+1$ additional $i$'s per $\nu$, with no contribution for $l>D\sigma$. In each case monotonicity bounds the error in the Riemann sum by $O(D)$, independently of the number of slopes. Thus
$$
          M\le D^2\left(\frac{\sigma^2}2+\frac14\sum_j E_j\right)
                    +O(D).
       \tag{9}
$$
No independence of the conditions is needed. For fixed $D$ only finitely many spaces occur, because the two expansions have a fixed finite set of coefficient positions. In particular we may choose one integral polynomial basis for each possibility in advance.

## 4. The fixed places

Let $N'=N-M$. Evaluate the chosen basis at $(U,X)$ and multiply by $c^D/Q$. By (8) this gives an integer vector of norm $\le\exp(O_D(u))$. It is nonzero for all sufficiently large $n$ by §2 and the finite choice of bases.

First consider the full rectangle, clearing by $c^D$. At infinity take $Z^iY^j$, $0\le i\le B,\ 0\le j\le D$. The average log absolute value is $Bu/2+D\log|ac|/2$. At each $q\in S$ retain the $Z^i$ multiplier in the bases below. The sum of its average log contributions at the finite primes cancels $Bu/2$. The savings below are for the remaining factors.

* If $q\mid s$, primitivity gives $q\nmid A$. Keep $Y^j$ to save $Dv_q(c)\log q/2$ on average. By (5), this equals $Dv_q(s)\log q/2+o_D(u)$.
* If $q\mid r$, use $(Y-Z)^j$ for $i\le B-D$ to save at least $Dv_q(r)\log q/2$ on average there, since $c(X-U)=-hr$.
* At $29\mid A$, both $r,s$ are units there. We have $v_{29}(A)<n$ eventually. Thus $(hr)^2\equiv c^2\bmod29^{v_{29}(A)}$, so $X\equiv\pm1\bmod29^{v_{29}(A)}$. Use $(Y\mp1)^j$ with the appropriate sign to save at least $Dv_{29}(A)\log29/2$ on average.
* At $q\ne29,\ q\mid A$, use $Y^{j\bmod2}(Y^2-2ZY-1)^{\lfloor j/2\rfloor}$ for $i\le B-D$. The quadratic factor, multiplied by $c^2$, evaluates to $\pm h^2 A$. The average saving there is at least $(D/4-O(1))v_q(A)\log q$.
* When $q\mid r,A$, one has $q\mid m$. If $2v_q(r)>v_q(m)$, then $v_q(A)=v_q(m)$ is negligible by (5), so use the second basis. Otherwise $v_q(r)$ is negligible, so use the fourth. All unassigned entries are monomials $Z^iY^j$.

These are bases by triangularity in $Y$. The loss from the final $D$ values of $i$ is $O(D^2u/B)$ on average. At each place, order the basis by decreasing absolute values at the input, and row-reduce the kernel in it. The pivot positions are distinct and each reduced value is bounded by a fixed multiple of its corresponding pivot value. There are finitely many possible matrices for each fixed $B,D$, giving independent systems of linear forms on the common integral vector. The total log loss from omitting $M$ basis values at each place is at most $M(B+O(D))u$. This uses $c^D$ in each term, the fact that powers of $U$ contribute at worst $-Bu$ in sum at finite places and nonnegatively at infinity, and the bound $\exp(O(Du))$ on the other nonzero integral factors. No fixed form vanishes infinitely often by the fixed-curve argument. Dividing by $Q$ saves $\log Q-\log[Q]_S$ per retained row. By (5), $C\mid U^2+1$ and $M_q=O_D(v_q(C))$, this is $\log Q-o_D(u)$.

Write
$$
  T=\log\frac{|ac|}{[rs]_S[A]_{\{29\}}[A]_{S\setminus\{29\}}^{1/2}},
     \qquad J=\sigma^2+\tfrac12\sum_j E_j .
$$
Thus the logarithm of the product of the linear forms is at most
$$
 N\bigl(DT/2+O((1+D^2/B)u)\bigr)+M(B+O(D))u
          -N'DuJ+o_D(u).
$$
Using $B=D^3$, (9), $T=O(u)$ and $J=O(1)$, and dividing by $N'Du$, this is at most
$$
          \frac{T}{2u}-\frac J2+O(1/D)+o_D(1).
$$
If $T/u\ge J-o(1)$ failed by a fixed positive amount on an infinite sequence, choose $D$ sufficiently large and fixed. The product would be exponentially small in $u$. Take a subsequence with the same basis and systems at each place. The integer Subspace Theorem cited in §2 puts infinitely many of these vectors in one proper rational subspace, giving a fixed nonzero polynomial relation in $U,X$. This contradicts §2.

Finally (4) gives $T\le(2\sigma-1)u+\log\mathcal E+O(1)$, since $A_0\mid A$. Therefore
$$
      \log\mathcal E\ge u(1-\sigma)^2+\tfrac u2\sum_j E_j-o(u).
$$
Use $CB_1=U^2+1$ to deduce (2).

## 5. The middle power of 29

In the ordinary class group of invertible ideals of $\mathcal O$, write
$$
        \mathfrak p_q=(q,g\sqrt m-1),\quad q=13,29,
        \qquad h_{29}=\operatorname{ord}[\mathfrak p_{29}],\qquad
        t_0=\frac{\log m}{2u}.
$$
Suppose $t_0\le1/4+o(1)$, as on a size-qualified benchmark hit or after removing any larger square divisor. All statements use the order $\mathcal O$, including when it is nonmaximal.

**Ambiguous representative.** Every class of order dividing two is represented by
$$
                \mathfrak a_L=(L,\sqrt m),\qquad
         L\mid m,\quad (L,m/L)=1,\quad L\le\sqrt m .
$$
Indeed conjugation sends any invertible ideal $\mathfrak a$ to the inverse class. For example, $\mathfrak a\bar{\mathfrak a}$ is locally generated by rational norms, and therefore is a rational principal ideal. If the class has order dividing two, write $\bar{\mathfrak a}=\alpha\mathfrak a$. Then $\alpha\bar\alpha=\pm1$, and one can multiply $\alpha$ by the unit $\varepsilon$ to take the plus sign. Choose $\gamma$ with $\gamma/\bar\gamma=\alpha$, using $\gamma=1+\alpha$ unless $\alpha=-1$, in which case take $\sqrt m$. The ideal $\gamma\mathfrak a$ is stable under conjugation. Scaling by a rational constant gives an integral primitive ideal, meaning it is contained in no $q\mathcal O$ for a rational prime $q$.

The coefficient of $\sqrt m$ in this ideal runs through all integers. Otherwise all such coefficients, and hence by multiplication by $\sqrt m$ all rational coefficients as well, would have a common prime divisor. Thus the ideal has basis $L,b+\sqrt m$ with $L>0$. Stability under conjugation implies $L\mid2b$, and closure under multiplication gives $L\mid b^2-m$. Since $m\equiv2\bmod8$, the 2-part of $L$ is at most 2, and $L\mid b$. Hence $L\mid m$ and the ideal is $\mathfrak a_L$. If $q\mid(L,m/L)$, multiplication by $\sqrt m/q$ preserves the ideal, contradicting invertibility via multiplication by its inverse. Finally
$$
       \mathfrak a_L^2=(L),\qquad
       \mathfrak a_L\mathfrak a_{m/L}=(\sqrt m)
$$
by coprimality. This gives the size convention after complementing $L$.

**Application.** The integer $h_{29}$ is even, since an odd power of 29 up to sign is $3$ or $5\bmod8$, whereas an odd norm in $\mathcal O$ is $1$ or $7\bmod8$. Choose $L$ representing the class of $\mathfrak p_{29}^{h_{29}/2}$ as above, and $w=(\log L)/u$. Then
$$
 \boxed{
 h_{29}\ \ge\
    \big(2t_0^2+2(t_0-w)^2-o(1)\big)\frac{nu}{\log13}.
 }                                                               \tag{10}
$$
For $t_0\to1/4$, the coefficient relative to $n^2\log29/\log13$ is at least $1/8-o(1)$, increasing to $1/4-o(1)$ if $L=U^{o(1)}$. In particular this improvement applies if $m$ has any prime-power component $q^{v_q(m)}=m U^{-o(1)}$, since $L$ contains either its full power or none of it. More generally a component at least $U^{t_0+\kappa}$ forces $t_0-w\ge\kappa$.

To prove (10), let $j=h_{29}/2$, take $k$ nearest to $j/n$, and put $b=nk-j$. Then $|b|\le n/2$. The relation
$$
      (U-1+g\sqrt m)=\mathfrak p_2\mathfrak p_{13}\mathfrak p_{29}^n,
                       \qquad \mathfrak p_2=(2,\sqrt m)
$$
follows by squaring the element and using its norm $-2U$, as in [Note 97](97-two-real-coordinates.md). By multiplying $\mathfrak a_L$ by $\mathfrak p_2^{k\bmod2}$ and removing a rational factor 2 if necessary, obtain $\mathfrak a_{L'}$ for $L'=L,2L$ or $L/2$. The ideal
$$
      \mathfrak a_{L'}\,\mathfrak p_{13}^{\,k}\,\mathfrak q_{29}^{\,|b|},
       \quad\text{where}\quad
      \mathfrak q_{29}=
      \begin{cases}
         \mathfrak p_{29}&b\ge0,\\
         \bar{\mathfrak p}_{29}&b<0,
      \end{cases}
$$
is principal. Its generator is primitive because the factors are pairwise coprime, the ramified part is primitive, and the split powers each use only one branch. It has absolute norm $A=L'13^k29^{|b|}>1$. Balancing and taking coordinate signs leaves its first coordinate divisible by $L'$. Neither coordinate vanishes since $A\ne1,m$.

If (10) fails by a fixed positive multiple of $nu/\log13$, then $k\log13/u\le1/8+o(1)$, hence $\log A/u\le1/4+1/8+1/2+o(1)=7/8+o(1)$. Here $G=\gcd(A,m)=L'$, since $A/L'$ is supported on 13 and 29. Moreover $L'\mid r$, giving $L'\mid B_2$, so $\mathcal M(C,B_2)\ge\log^2 L'$. Use (2) with $S=\{13,29\}$. Dividing by $u$ gives
$$
      \frac{k\log13}{2u}\ge
          \frac{\log\mathcal E}{u}
          \ge (t_0-w/2)^2+w^2/4-o(1),
$$
since $w=(\log L')/u+o(1)\le t_0+o(1)$ and $e\ge1$. Substituting $k=h_{29}/(2n)+O(1)$ contradicts the assumed failure. The special representative contributes an extra term even when $L'$ has repeated prime factors, because the whole of $L'$ divides $r$.

This strengthens the boundary coefficient $1/80$ in [Note 97](97-two-real-coordinates.md) to at least $1/8$ at the cost of effectivity. Neither lower bound provides a matching upper bound.

## 6. Scope of the checks

[MovingJetMass.lean](../lean/MovingJetMass.lean) proves the finite mass and weighted sum identities given the layer decomposition, the lower bound for each local barrier and the uniform grid estimate used in (7)–(9). It also checks the common valuation and gcd-square inequalities, a polynomial identity, and the real scalar implications for (2), (3) and (10) in the limit. The Diophantine approximation, basis selection, and quadratic ideal arguments are written proofs.

[Integer and rational checks](../scripts/moving_jet_mass.py) include 1,712 inputs with nontrivial common mass, 5,136 valuation profiles and 8,497 divisibilities. The weights in the finite optimization are rational test inputs, so no numerical logarithm determines a comparison. The script includes 42 constructed cases with all three additional contributions positive. These last cases use the local identities (6) on deliberately chosen integers $U$, without imposing $U=13\cdot29^n$. They test simultaneous divisibility and do not test the asymptotic conclusion.
