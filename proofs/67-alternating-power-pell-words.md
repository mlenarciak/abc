# Alternating powers in benchmark Pell periods

Let $U=13\cdot29^b$ and suppose $U^2+1=mP^2$, $U^3\le13^3P^4$. At the first two benchmark indices $b=227,483$, the ordinary continued fraction of $\sqrt m$ cannot have the following half-word **at any length $k\ge4$**. Start with any integers $A\ge1$, $F\ge2$. The full interior word is the palindrome of $k$ successive pairs

$$
 (AF^j,AF^{k-1-j}),\qquad 0\le j< k.
$$

Here $P$ is the denominator of the negative Pell convergent specified by that word. The result also excludes every $k\ge6$ at $b=739$. It allows every integer part, composite $P$ and arbitrary prime factors of $m$. The unrestricted square-divisor question at these indices remains open. [Earlier four-digit exclusions](64-the-second-period-nine-trace.md) · [Convergent and benchmark cutoff](51-short-negative-pell-periods.md)

## Why the center and the base are forced

Use $C(x)=\left(\begin{smallmatrix}x&1\\1&0\end{smallmatrix}\right)$. Write $H$ for the matrix of the first $k$ digits, $S=HH^{\mathsf T}=\left(\begin{smallmatrix}P&D\\D&C_0\end{smallmatrix}\right)$, and $z=F^k$. For $M_j=C(AF^j)C(AF^{k-1-j})$, put

$$G=\operatorname{diag}(F,1),\qquad N=\begin{pmatrix}F+A^2z&A\\Az&1\end{pmatrix}.$$

Multiplication gives $M_jG^{j+1}=G^jN$. Thus $(M_0\cdots M_{j-1})G^j=N^j$ for $0\le j\le k$, and in particular

$$ SG^k=N^k. \tag{3}$$

This matrix commutes with $N$. Comparing its top right entry in the two products gives the identity

$$ A C_0+(A^2z+F-1)D=AzP. \tag{C}$$

For an arbitrary integer part $t$, the convergent gives $U=tP+D$. Expanding its Pell equation with $PC_0-D^2=1$ gives $2tD+C_0=(m-t^2)P$. Subtraction using (C) shows $P\mid(2At-A^2z-F+1)D$. Since $PC_0-D^2=1$, the factor $D$ can be canceled.

The top left continuant of the half-word is at least the product of its digits. Their exponents are a permutation of $0,\ldots,k-1$, giving $P\ge A^{2k}F^{k(k-1)}$. For $k\ge4$ this implies $P>A^2z+F-1$, since $A^2z+F-1<2A^2F^k$ and $F^{k(k-2)}\ge2^8$. It also gives $P\ge2^{12}A^8$, hence $P^2>(26A)^3$. Since $D,t\ge0$, the size bound gives $t^3\le13^3 P$ and consequently $(2At)^3<P^3$. Comparing the two residues in $[0,P)$ forces

$$ F=1+AR,\qquad 2t=AF^k+R,\qquad R=2t-AF^k>0. \tag{D}$$

If $A$ were odd, the right side for $2t$ would be $1\bmod2$. Thus $A$ is even, and (D) forces $R$ even too. For every $b$ this already rules out every base $F\not\equiv1\pmod A$, and every odd initial digit, throughout this family. [Lean matrix telescoping](../lean/PellAppellWords.lean) · [Lean center congruence, size and parity](../lean/PellTowerCenters.lean)

## Finite fibers at 227, 483 and 739

For positive even $A,R$ write $T=(AF^k+R)P+2D$. Equation (C) gives $C_0+(AF^k+R)D=F^kP$. Thus with $t=(AF^k+R)/2$, $m=t^2+F^k$, and $U=tP+D$, the integer identity $U^2+1=mP^2$ holds. Here $0<F^k<2t+1$, and $2t$ exceeds every interior digit. The continued-fraction matrix therefore fixes $\sqrt m$, and its unique largest digit gives minimal period $2k+1$. Also $U<(t+1)P\le AF^kP$, and $P\ge A^{2k}F^{k(k-1)}\ge A^3 F^{3k}$ for $k\ge4$. Hence even the stronger test $U^3<P^4$ holds on these positive rows. The benchmark difficulty for this family is the exact trace $T=26\cdot29^b$.

Positivity gives

$$ T\ge A^{2k+1}F^{k^2}> A^{(k+1)^2}R^{k^2},\qquad T\ge2^{2k+1}5^{k^2}. \tag{H}$$

For each $k$ the smaller coordinate is at most $\lfloor T^{1/((k+1)^2+k^2)}\rfloor$. For each auxiliary prime through 109 or 251 the verifier computes the full grid of traces directly from the digits. Each row or column of the grid supplies necessary residues for the respective coordinate. A packed sieve intersects these one-coordinate tests over the entire interval. At every remaining even value, strict monotonicity in the other coordinate permits exact binary search, bounded by (H). Small intervals are exhausted directly. The second bound in (H) increases strictly in $k$, so a single comparison proves the upper cutoff for all later lengths.

| $b$ | First new $k$ tested | Smaller-coordinate bound at that $k$ | Final $k$ requiring a finite search |
|---:|---:|---:|---:|
| 227 | 5 | 291,900 | 21 |
| 483 | 5 | 400,416,144,150 | 31 |
| 739 | 6 | 5,381,545,119,806 | 38 |

For example, after all projection tests at $(b,k)=(483,5)$ there are seven possible fixed values of $A$ and twenty of $R$. Exact substitution and bisection exclude all 27. Combining the first two lines with the earlier $k=4$ result covers every $k\ge4$ at those two indices. At 739, $k=4,5$ are still separate questions. The checker compares its bit packing to a direct enumeration on a known nonempty fiber and tests each projection against an independently evaluated integer control. [Exact fiber checker](../scripts/benchmark_appell_fibers.py) · [Packed projection](../scripts/benchmark_packed_projection.c) · [Previous $k=4$ certificates](65-the-positive-period-thirteen-word.md)

## An integral power and the full Appell identities

For any $k\ge1$ put $F=1+AR$, $s=AF^k+R$ and $K=P-AD$, and let $L_j$ be the top left entry after $2j$ digits, with $L_{-1}=1$. In the free quadratic algebra generated by $\lambda^2=s\lambda+F^k$, let $\epsilon=D+P\lambda$. Then

$$
 (1+A\lambda)^k=(\lambda-s)\epsilon,\qquad
 \operatorname{Tr}(\epsilon)=T,\qquad \operatorname N(\epsilon)=-1.                    \tag{1}
$$

Define $\widehat B_0=1$, $\widehat B_1=K$ and

$$
 \widehat B_{n+2}=(2K+TA)\widehat B_{n+1}-(K^2+TKA-A^2)\widehat B_n.
$$

For **every** $1\le n\le k+1$ one has

$$
 \widehat B_n=P^{n-1} L_{k-n},\quad
 2K+TA=P(1+F+A^2F^k),\quad K^2+TKA-A^2=FP^2.                         \tag{2}
$$

In particular the two terminal values are $P^{k-1}$ and $P^k$. For positive even $A,R$, formula (1) realizes $\epsilon=tP+D+P\sqrt m$ for the $t,m$ above. Conjugating $S C(2t)$ by $C(t)$ gives the matrix $\left(\begin{smallmatrix}tP+D&mP\\P&tP+D\end{smallmatrix}\right)$, whose positive fixed point is $\sqrt m$. The unique occurrence of its largest digit rules out a proper period divisor.

### Proof

Use the matrices of (3) and set $Q=\operatorname{tr}N=1+F+A^2F^k$. Put $J=\left(\begin{smallmatrix}s&1\\F^k&0\end{smallmatrix}\right)$. It satisfies $J^2=sJ+F^k I$ and $N=I+AJ$. The assignment $c+d\lambda\mapsto cI+dJ$ is faithful since one reads $c,d$ from the bottom right and top right entries. From (3) at $j=k$ one obtains

$$
 (1+A\lambda)^k=C_0+D\lambda,\qquad C_0+sD=F^kP.                         \tag{4}
$$

Expanding $(\lambda-s)(D+P\lambda)$ proves the first assertion of (1). Also $PC_0-D^2=1$ since $\det S=1$. The conjugate of $\lambda$ is $s-\lambda$, so $\operatorname N(\epsilon)=D^2+sPD-F^kP^2=-1$ by (4). In particular $T^2+4=(s^2+4F^k)P^2$. As $K+A\epsilon=P(1+A\lambda)$, applying trace and norm gives the two coefficient identities in (2), using $\operatorname N(1+A\lambda)=F$.

The top left entry of $N^j$ is $F^jL_j$. Cayley–Hamilton gives $L_j=QL_{j+1}-FL_{j+2}$ for $0\le j\le k-2$. The recurrence holds also at $j=-1$, since $L_1=1+A^2F^{k-1}$ and $Q-FL_1=1$. The first column of $N$ minus $AF^k$ times its second column is $(F,0)^{\mathsf T}$. Multiplying by the first row of $N^{k-1}$ gives $F^k(P-AD)=F^kL_{k-1}$, so $K=L_{k-1}$. These cancellations may be performed over $\mathbf Q(A,R)$. The resulting polynomial identities hold at all specializations. Now the recurrence for $\widehat B_n$ has coefficients $PQ$ and $FP^2$. Its first two values and the backwards recurrence for $L_j$ prove (2) by induction. At the second step $\widehat B_2=P(QK-FP)$, so the argument also applies when $k=1$.

## The rational inverse at every half-length

Define $B_j(w,T)=\widehat B_j(w,1,T)$. In the quadratic algebra $z^2=Tz+1$,

$$
    (w+z)^j=B_j+(B_{j+1}-wB_j)z.                                         \tag{5}
$$

The constant coefficients satisfy the defining recurrence by the quadratic equation of $w+z$. Multiplication by $w+z$ then gives the displayed $z$ coefficient. For a fixed trace $T$ choose $w$ with $b=B_k(w,T)$ and $c=B_{k+1}(w,T)$ both nonzero. Put

$$
 v=c/b,\qquad A=v^{k-1}/b,\qquad P=v^k/b,\qquad D=v-w,
 \qquad F=(w^2+Tw-1)/v^2,\qquad R=(F-1)/A.                              \tag{6}
$$

These parameters have precisely the prescribed trace, denominator $P$ and row entry $D$. Conversely every row with $AP\ne0$ has these coordinates at $w=K/A$. For integer rows one has $P\equiv K\equiv1\pmod A$ because every pair is the identity modulo $A$, so $w$ is in lowest terms when $A\ne0$. At $A=0$, the full matrix is the identity and the trace is $R$.

For the forward assertion set $\lambda=(z-D)/P$, $s'=(T-2D)/P$ and $\gamma=(w+z)/v=1+A\lambda$. Formula (5) gives

$$
    \gamma^k=(1+Dz)/P=z(\lambda-s').
$$

Here $\operatorname{Tr}(\lambda)=s'$, $\operatorname N(z)=-1$ and $\operatorname N(\gamma)=F$, so $\operatorname N(\lambda)=-F^k$. Taking the norm of $1+A\lambda$ gives $s'=AF^k+R$. Now $\gamma^k=(PF^k-s'D)+D\lambda$. Comparing the two coefficients with (4) identifies the true $D$ and then the true $P$ over the rational function field. Clearing the powers of $bc$ in these rational identities yields all defined specializations, including $F=0$. Conversely (2) at $k,k+1$ gives $P/A=c/b$ and $A=v^{k-1}/b$, and the norm identity gives the stated $F$. This proves both directions.

## The exact consecutive resultant

For every $j\ge1$ one has

$$
   \operatorname{Res}_w(B_j,B_{j+1})=(T^2+4)^{j(j-1)/2},\qquad
   \partial_w B_j=jB_{j-1}.                                                \tag{7}
$$

The derivative follows by taking constant coefficients in (5). To compute the resultant let $r,u$ be the two roots of $z^2-Tz-1$, $\delta=r-u$ and $q(w)=(w+r)(w+u)$. Then

$$
    B_j(w)=\frac{r(w+u)^j-u(w+r)^j}{\delta}.
$$

In particular $B_j(-r)B_j(-u)=(-1)^j(T^2+4)^{j-1}$. All $B_j$ are monic of degree $j$. Reducing $B_{j+1}$ modulo $B_j$ gives $-qB_{j-1}$. Multiplicativity of the resultant and $j(j-1)$ even therefore yield $\operatorname{Res}(B_j,B_{j+1})=(T^2+4)^{j-1}\operatorname{Res}(B_{j-1},B_j)$. The initial resultant is one. The argument in $\mathbf Q(T)$ proves the polynomial identity over $\mathbf Z[T]$. It also gives $\operatorname{disc}_w B_j=(-1)^{j(j-1)/2}j^j(T^2+4)^{(j-1)(j-2)/2}$ for $j\ge2$.

## Local fibers at all half-lengths

Let $\ell$ be an odd prime, $h\ge1$ and $T$ a target modulo $\ell^h$ with $\ell\nmid T^2+4$. The number of pairs $(A,R)$ modulo $\ell^h$ of this trace is

$$
 \ell^{h-1}\bigl(\ell+1-r_k-r_{k+1}\bigr),\qquad
 r_j=\#\{w\in\mathbf F_\ell:B_j(w,T)=0\}.                                 \tag{8}
$$

Indeed $T^2+4=(s^2+4F^k)P^2$ forces $P$ to be a unit. Where $A$ is a unit, (2) forces both $B_k(K/A),B_{k+1}(K/A)$ to be units, and (6) and its inverse give the bijection over the local ring. Each admissible $w$ modulo $\ell$ has $\ell^{h-1}$ lifts. Equation (7) makes the two excluded root sets disjoint.

Where $\ell\mid A$, the congruence $K\equiv1\pmod\ell$ gives the coordinate $x=A/K$. Define $L=x^k B_k(1/x,T)$, $B=x^{k+1}B_{k+1}(1/x,T)$, and $J=((1+Tx-x^2)L^2-B^2)/x$. These are integer polynomials and $L(0)=B(0)=1$. Formula (6) becomes

$$
 A=xB^{k-1}/L^k,\qquad P=B^k/L^{k+1},\qquad K=B^{k-1}/L^k,\qquad R=JL^k/B^{k+1}.
$$

The rational identities and their inverse give identities over $\mathbf Z$ after clearing the displayed denominators. In the reverse direction $x=A/K$ is defined after inverting $K$, and (6) proves the identities first over $\mathbf Q(A,R)$, so the cleared identities can also be evaluated on rings with nilpotents. Every $x\in\ell\mathbf Z/\ell^h$ gives exactly one such pair. The boundary value is $(A,R)=(0,T)$, since $J(0)=T$ by (5) and the absence of a $w^{j-1}$ term in $B_j$. This accounts for the remaining $\ell^{h-1}$ pairs.

The $r_j$ can be read from one cyclic group for any nonsingular target. Write $r,u$ for the roots of $z^2-Tz-1$ and put $N=\ell-\left(\frac{T^2+4}{\ell}\right)$. In the split case use $\mathbf F_\ell^\times$. In the nonsplit case use the norm-one group in $\mathbf F_{\ell^2}^\times$. Their respective orders are $N$. The fractional linear coordinate $v=(w+r)/(w+u)$ turns the zero condition in (7) into $v^j=r/u$. For split roots, $v=0,\infty$ cannot solve it. For conjugate roots, Frobenius sends $v$ to $1/v$ and the map identifies $\mathbf P^1(\mathbf F_\ell)$ with the norm-one group. In both cases $w=\infty$ gives $v=1$, which cannot be a solution since $r\ne u$. Thus, with $d=\gcd(j,N)$, one has $r_j=d$ when $(r/u)^{N/d}=1$ and $r_j=0$ otherwise.

For the two benchmark primes one has $T\equiv0\pmod\ell$. In this case $2B_j(w,0)=(w+1)^j+(w-1)^j$. The change $u=(w+1)/(w-1)$ gives $u^j=-1$, with $w=1$ never a zero. Thus $r_j=d_j$ if $d_j=\gcd(j,\ell-1)$ divides $(\ell-1)/2$, and $r_j=0$ otherwise. At $k=4$, (8) gives $13^h,29^h$. At $k=5$ it gives $7\cdot13^{h-1},27\cdot29^{h-1}$. At $k=6$ it gives $7\cdot13^{h-1},21\cdot29^{h-1}$.

The earlier period-nine formulas are the case $k=4$. The arbitrary-index matrix power, quadratic identity, discriminant transfer and Appell values have Lean proofs. The Appell formula is kernel-checked over every commutative ring by polynomial specialization. The rational inverse, resultant and finite-field counts above are written proofs. The independent computation includes 882 signed words, 486 rational specializations, 10 symbolic resultants, 459 finite-field counts and 126 prime-square counts. [Period nine](63-the-period-nine-trace.md) · [Lean certificates](../lean/PellAppellWords.lean) · [Exact algebra checks](../scripts/benchmark_appell_words.py)

## Two shifted valuation identities

With $V_0=2$, $V_1=Q$, $U_0=0$, $U_1=1$, let both sequences follow $W_{j+2}=QW_{j+1}-FW_j$. Then

$$
  AF^k T=V_{k+1}-V_k,\qquad F^kP=U_{k+1}-U_k,\qquad D=AU_k.              \tag{9}
$$

Indeed $\epsilon=\lambda(1+A\lambda)^k/F^k$ by (1). Taking traces after $A\lambda=(1+A\lambda)-1$ gives the first identity. The other two follow from $N^k=U_k N-FU_{k-1}I$ and (3).

For every $k\ge1$, as polynomial congruences after $F=1+AR$,

$$
 \begin{aligned}
 R(T-R)+1&\equiv -k(1+A^2)F^k\pmod{F^{k+1}},\\
 R^2(P-1)-1&\equiv ((k-1)A^2-(k+1))F^k\pmod{F^{k+1}}.                  \tag{10}
 \end{aligned}
$$

For details expand $Q=1+F+y$ with $y=A^2F^k$. At $y=0$, $V_{k+1}-V_k=(F-1)F^k$. The coefficient of $y$ is $1+F+\cdots+F^{k-1}+(k+1)F^k$, since $\partial_Q V_j=j U_j$ (differentiate the two root powers) and $U_j(1+F,F)=1+\cdots+F^{j-1}$. The coefficient of $y^2$ is $k\bmod F$, found by setting $F=0$ in $(1+y)^{k+1}-(1+y)^k$. By (9), $T-R$ is $A$ times the divided difference in $y$. Multiplying by $R$ substitutes $AR=F-1$. Adding one gives the first residue.

For the second, the generating function for $U_{k+1}-U_k$ is $(1-x)/((1-x)(1-Fx)-yx)$. Its constant coefficient in $y$ at index $k$ is $F^k$. Its linear coefficient is $H=\sum_{j=0}^{k-1}(j+1)F^j$, and its quadratic coefficient modulo $F$ is $k-1$, by expanding the same generating function at $F=0$. By (9), $P-1$ is $A^2$ times the divided difference in $y$. Since $(F-1)^2H=1-(k+1)F^k+kF^{k+1}$, the second residue follows. Terms of order $y^2$ in either divided difference are multiples of $F^{2k}$, hence of $F^{k+1}$.

If an odd prime $\ell$ satisfies $e=v_\ell(F)>0$ and $v_\ell(T)\ge(k+1)e$, then $R^2\equiv A^2\equiv1\pmod{\ell^e}$ by (10) and $AR=F-1$. Reducing the leading coefficients in (10) and subtracting gives

$$
 R^2-1\equiv 2kF^k,\qquad P-2\equiv-2(k+1)F^k\pmod{\ell^{(k+1)e}}.       \tag{11}
$$

Thus $v_\ell(R^2-1)=ke$ when $\ell\nmid k$, and $v_\ell(P-2)=ke$ when $\ell\nmid k+1$. In particular both valuations are exactly $4e$ at 29 in the period-nine branch with $29\mid F$ and $5e\le b$.

### One further term at every half-length

More generally, for an alternating-power word of half-length $k\ge2$, let $e=v_\ell(F)>0$ at an odd prime. Assume $v_\ell(T)\ge(k+2)e$. With $P,R,F,T$ as above, modulo $\ell^{(k+2)e}$ one has

$$
  R^2-1\equiv 2kF^k-2(k+1)F^{k+1},\qquad
  P-2\equiv-2(k+1)F^k+2kF^{k+1}.                                       \tag{12}
$$

Thus $k(P-2)+(k+1)(R^2-1)\equiv-2(2k+1)F^{k+1}$, with valuation exactly $(k+1)e$ when $\ell\nmid2k+1$.

For a derivation set $f=F$, $h=A^2f^k$, $Q=1+f+h$. Use the Lucas recurrences $V_0=2,V_1=Q$, $U_0=0,U_1=1$, and $Z_{j+2}=QZ_{j+1}-fZ_j$. The word gives $Af^kT=V_{k+1}-V_k$ and $f^kP=U_{k+1}-U_k$. The constant terms in $h$ of these two differences are $(f-1)f^k$ and $f^k$. Their linear coefficients are respectively $1+\cdots+f^{k-1}+(k+1)f^k$ and $\sum_{j=0}^{k-1}(j+1)f^j$. Their quadratic coefficients modulo $f^2$ are

$$ k+(2k-1)f,\qquad (k-1)+3(k-2)f.$$

For the first, $V_j=Q^j-jfQ^{j-2}\bmod f^2$ for $j\ge2$. For the second, the generating function of $U_{k+1}-U_k$ is $(1-x)/((1-x)(1-fx)-hx)$. The coefficient of $h^2x^k$ is the coefficient of $x^{k-2}$ in $(1-x)^{-2}(1-fx)^{-3}$. Terms of degree at least two in the divided differences are multiples of $f^{2k}$, already divisible by $\ell^{(k+2)e}$. Using $AR=f-1$ now gives the expansions of $R(T-R)+1$ and $R^2(P-1)-1$. Their leading terms give $R^2\equiv1\pmod{\ell^{ke}}$, hence $A^2=(f-1)^2/R^2\equiv1-2f\pmod{\ell^{2e}}$. Substituting this in the two expansions gives $R^2-1$ as in (12) and $R^2(P-1)-1\equiv-2f^k-2f^{k+1}$. Subtracting $R^2-1$ proves the assertion about $P-2$.

The computation checks 55 choices of word length and prime. [Finite controls](../scripts/benchmark_trace_annulus.py)

## What the size condition can force on other words

Even prescribing the benchmark trace modulo any fixed integer and imposing the stronger inequality $U^3<p^4$ cannot force a Pell half-word into this alternating family. In fact fix any benchmark $U_b=13\cdot29^b$ and any $M\ge1$. There are infinitely many ordinary negative Pell convergents $U^2+1=m'p^2$ with $(U,p)\equiv(U_b,1)\pmod M$, $U^3<p^4$, and a first complete denominator that is a square with maximal power exponent exactly two. This excludes every $k\ge4$ in this note and also the signed six-digit chart, whose first complete denominator is a fourth power. The construction permits composite $p$. A separate example below has prime $p$.

Start with the $k=4$ positive word, $m=t^2+F^4$. For an integer $h\mid P$ with $1\le h\le A$, put $p=P/h$, $m'=h^2m$. Then $U^2+1=m'p^2$. The inequality $h(\sqrt m-t)=hF^4/(\sqrt m+t)<h/A\le1$ gives $\lfloor\sqrt{m'}\rfloor=ht$. Its first complete denominator is $\Delta=m'-(ht)^2=h^2F^4$. The fundamental negative unit $U+P\sqrt m$ lies in $\mathbf Z[h\sqrt m]$. A smaller positive unit of norm minus one in this suborder would also be a smaller one in $\mathbf Z[\sqrt m]$. From $U<AF^4P$ and $P\ge A^8F^{12}$ we obtain $U^3<P^4/A^5\le p^4$.

Put $a=2M$ and choose $h=P(a,0)=a^8+7a^6+15a^4+10a^2+1$. Then $h$ is odd and $h\equiv1\pmod M$. Writing $d=a^4+7a^2/2$, the differences $h-(d+1)^2=3a^2(a^2+4)/4$ and $h-(d+2)^2=-(a^2+2)(5a^2+6)/4$ place $h$ strictly between consecutive squares. Choose distinct odd primes $\ell,q$ outside the support of $2Mh\cdot13\cdot29$. By the Chinese remainder theorem impose

$$ (A,R)\equiv(0,2U_b)\pmod{2M},\quad (A,R)\equiv(a,0)\pmod h,\quad (A,R)\equiv(1,\ell-1)\pmod{\ell^2},\quad (A,R)\equiv(0,0)\pmod q.$$

Take positive $R$ and let $A\ge h$ vary in its progression. The boundary values $P(0,R)=1$, $2U(0,R)=R$ give $(p,U)\equiv(1,U_b)\pmod M$. The other conditions give $h\mid P$, $F\equiv1\pmod h$, $v_\ell(F)=1$ and $q\mid U$. Thus $U$ has a prime outside the benchmark trace support. We have $v_\ell(\Delta)=4$. At any prime $z$ with $v_z(h)$ odd, $v_z(\Delta)=2v_z(h)\equiv2\pmod4$. Consequently the greatest common divisor of all prime valuations of $\Delta$ is exactly two. Taking $M$ divisible by $13^2 29^{b+1}$ also preserves the exact benchmark valuations at 13 and 29. [Center classification for the signed chart](65-the-positive-period-thirteen-word.md)

At $(A,R,h)=(104863605600,422994,17)$, the original and modified minimal periods are 9 and 15. The modified denominator $p=P/17$ is a 287-digit prime. The original $m=2\cdot5\cdot1801\cdot q$ is squarefree with $q$ a 151-digit prime, and the negative unit is fundamental in the maximal order. The modified radicand is $17^2m$. Its first complete denominator has valuations 2 and 4 at 17 and 43. The 366-digit $U$ satisfies $13\cdot29^{227}<U<13\cdot29^{483}$ and $U\equiv13\cdot29^{739}\equiv60697\pmod{75400}$, with $v_{29}(U)=1$. This supplies a prime and maximal-order control off the exact trace. [Lean rescaling transfer](../lean/PellTowerCenters.lean) · [Primality, continued fractions and maximal-order checks](../scripts/benchmark_nonalternating_control.gp)

## Fixed primes in the first digit and the common base

Fix $k\ge4$ and finite prime sets $S,\Sigma$. On positive rows whose trace $T$ has prime support in $\Sigma$, the parts of $A,F$ supported on $S$ satisfy, for every $\varepsilon>0$ and all sufficiently large $T$,

$$ A_S\le T^{1/(4k^2(k+1)^2)+\varepsilon},\qquad
F_S\le T^{1/(2k^2(k+1)^2)+\varepsilon},\qquad
F_{S^c}\ge F^{1-2/(2k+1)^2-\varepsilon}. $$

The estimates are for fixed $k$ and count multiplicity. For example $k=4$ yields $v_{29}(A)\le(1/1600+\varepsilon)b+O(1)$ on the exact trace. This last assertion also holds on Note 65’s signed chart, by the signed height and fixed-curve argument in Note 66.

For a word with digits $z_i$, the entry recurrence bounds each continuant by $\prod_i(1+z_i)$ over its digits. Since $A,R\ge2$, it follows together with (H) that $T\asymp_k A^{(k+1)^2}R^{k^2}$. The trace polynomial has nonnegative coefficients and has the displayed corner monomial, from the product of all half-digits in $P$ and the leading term of $AF^k$. The two separate degrees cannot exceed these exponents, by the same upper bound with one variable fixed. Every fixed curve in $(A,R)$ has algebraically dependent images $(P,m)$ under the polynomial formulas above. Note 59 bounds $P$ on these integral images when the trace has fixed prime support. The lower bound for $P$ then bounds $A,R$. On $A=0$ the trace is $R$, of residue-field degree 1. On $1+AR=0$ all half-digits after $A$ vanish, so $P=1+A^2$, $D=A$, and $T=R-1/R$, of degree 2. Inserting these degrees and the bidegree $((k+1)^2,k^2)$ into Note 66 gives the three estimates. The bound $T\ll_k F^{(k+1)^2}$ absorbs the arbitrarily small loss in the last one. [Fixed-curve result](59-curves-of-pell-digits.md#a-finite-set-of-trace-primes) · [Finite-prime criterion and signed version](66-the-prime-factors-of-the-period-nine-digit.md#three-choices-of-monomials)
