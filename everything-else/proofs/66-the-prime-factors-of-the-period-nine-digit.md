# Prime factors of the digit \(F=1+AR\) at sparse traces

Let $A,R$ be positive even integers in the period-nine family of Note 63, $F=1+AR$, and $T=\Theta(A,R)$ its trace. Fix a finite set $\Sigma$ containing the prime factors of $T$, and another finite set of primes $S$. Write $n_S=\prod_{p\in S}p^{v_p(n)}$ and $n_{S^c}=n/n_S$. For every $\varepsilon>0$, all sufficiently large such rows satisfy

$$
 F_{S^c}\ge T^{1/25-\varepsilon},\qquad
 F_S\le T^{1/800+\varepsilon},\qquad
 F_{S^c}\ge F^{79/81-\varepsilon}.
$$

In particular these estimates apply to $T=26\cdot29^{227+256j}$ with an arbitrary cofactor and without assuming primality of the Pell denominator. Each prime power is counted with its full multiplicity. A power lower bound for the largest exterior prime, the radical, or the cubefree part remains open. The estimates are ineffective. [Trace and previous exterior bound](63-the-period-nine-trace.md#the-shifted-quadratic-and-the-primes-of-f)

## The divisor \(F=0\) has residue degree two

Write $t=\Theta(A,R)$ as a rational function on the affine plane with indeterminates $A,R$, and use $K=\mathbf Q(t)$ as coefficient field. The trace has degree 25 in $A$, degree 16 in $R$ and coefficient one on $A^{25}R^{16}$. The kernel of $K[X,Y]\to\mathbf Q(A,R)$ at $X=A,Y=R$ is the principal ideal $(\Theta(X,Y)-t)$. Indeed the corresponding presentation before passing from $\mathbf Q[t]$ to $K$ simply eliminates $t$. The leading monomial of its generator is $X^{25}Y^{16}$ for any monomial order. Thus all $A^iR^j$ with $i<25$ or $j<16$ are linearly independent over $K$. [Digit-matrix coefficient check](../scripts/benchmark_trace_exterior.gp)

The polynomial $F=1+AR$ is irreducible. At its generic point $A=-1/R$, and $t=R-1/R$ by the polynomial identity $F^4\mid Rt-R^2+1$. The residue field $\mathbf Q(R)$ has degree two over $K$ since the discriminant $t^2+4$ of $R^2-tR-1$ is a nonsquare in $\mathbf Q(t)$. The $F$-adic valuation is zero on $K^\times$. The complementary congruence $F\mid At-A^2+1$ also follows from

$$
 At-A^2+1=F(At-AR+1)-A^2(Rt-R^2+1).
$$

Using just these two congruences in dimension two gives $F_S^4\le R^3 T^\eta$ and $F_S\le A^3 T^\eta$ for each $\eta>0$ eventually. The second follows by applying the same argument as Note 63 with $A$ in place of $R$. At $R\le A^4$ the first bound gives $F_{S^c}\ge AR^{1/4} T^{-\eta/4}$, and at $R\ge A^4$ the second gives $F_{S^c}\ge R/A^2\,T^{-\eta}$. Both yield the intermediate exponent $2/89$ since $T\ll A^{25}R^{16}$. The proof below uses many monomials at once. [Kernel-checked congruences](../lean/PellTraceExterior.lean) · [Two-dimensional argument](63-the-period-nine-trace.md#the-shifted-quadratic-and-the-primes-of-f)

## A bound for each finite set of monomials

Let $E$ be a set of $d\ge3$ independent monomials from the preceding paragraph. Put $I=\sum_{(i,j)\in E}i$, $J=\sum_{(i,j)\in E}j$, and $L=\sum_{h=0}^{d-1}\lfloor h/2\rfloor$. For every $\eta>0$, and all sufficiently large rows,

$$
 F_S\ \le\ A_{S^c}^{I/L}\,R_{S^c}^{J/L}\,T^\eta . \tag{1}
$$

Enlarge $S$ to contain $\Sigma$. A bound of this form for the enlarged set implies the same bound for the original one.

In the $K$-span $V$ of $E$, let $V_k$ be the subspace with $F$-order at least $k$. The map $g\mapsto (g/F^k)\bmod F$ has kernel $V_{k+1}$ on $V_k$ and takes values in a two-dimensional $K$-space. Hence $\operatorname{codim}_V V_k\le 2k$. Choose a basis $G_0,\dots,G_{d-1}$ with $\operatorname{ord}_F(G_h)\ge\lfloor h/2\rfloor$ whose coefficients are polynomials in $t$ and whose constant coefficient matrix is invertible over $\mathbf Q$. To justify the last condition, take the lattice $\mathbf Q[t]_{(t)}^d$ in the basis $E$. Each intersection with $V_k$ is saturated. The successive inclusions are inclusions of direct summands, since torsion-free finite modules over a discrete valuation ring are free. The decreasing flag terminates since a nonzero rational function has finite $F$-order and $V$ is finite dimensional. Lifting bases of its successive quotients gives the required basis at $t=0$. Clearing polynomial denominators nonzero at zero preserves independence there. After substituting $t=\Theta$, $F^{\lfloor h/2\rfloor}$ divides $G_h$ in $\mathbf Q[A,R]$. Fixed nonzero integer scalings make both the coefficient polynomials and these polynomial quotients integral.

Let $D$ bound the degrees in $t$ of the resulting coefficients. For $M\ge D$, use the vector of all monomials $t^k A^iR^j$ for $0\le k\le M$, $(i,j)\in E$. Take the ordinary coordinate forms at infinity. At each $p\in S$ dividing $F$ take the forms $t^kG_h$ through $k=M-D$ and the ordinary coordinate forms in the remaining degrees. They fit in the vector and are linearly independent over $\mathbf Q$. In a linear relation, the lowest nonzero $t$-degree in the coefficient vectors sees the invertible constant coefficient matrix, or the identity for the remaining degrees. At every other prime of $S$ use the ordinary coordinate forms. There are finitely many choices of these systems.

The product of all absolute values in Schlickewei's theorem is at most

$$
 (A_{S^c}^I R_{S^c}^J)^{M+1}\,F_S^{-(M-D+1)L}. \tag{2}
$$

All powers of $T$ at infinity cancel against their finite-place factors since $T$ is an $S$-unit. At primes dividing $F$ both $A$ and $R$ are units. At the other primes of $S$ their factors cancel the corresponding parts of the archimedean product. The vector has polynomial height in $T$ for fixed $E,M$, since $A,R\le T$. Dividing the vector by its common divisor $c$ divides the product by $(c/c_S)^n\ge1$, where $n$ is the number of forms at each place. All sets $E$ used below contain $1$, so those vectors are already primitive. [Schlickewei's Subspace Theorem, Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)

If (1) fails on an unbounded sequence, put $B=A_{S^c}^I R_{S^c}^J$. The product in (2) is then less than $B^D T^{-\eta L(M-D+1)}$. Choose fixed $M$ so large that $D/(M-D+1)<\eta L/(2(I+J+1))$. Since $B\le T^{I+J}$, the product is smaller than $T^{-\eta L(M-D+1)/2}$. The Subspace Theorem places the primitive vectors on finitely many proper linear subspaces. Each nonzero relation among their coordinates cuts out a **proper curve or a finite subset** in $(A,R)$, by the $K$-independence of $E$.

Every fixed such curve contains only finitely many of the rows. Indeed $P$ and $m$ are polynomial functions of $(A,R)$ over $\mathbf Q$, $mP^2=1+(T/2)^2$, and the primes of the integer $T/2$ lie in a fixed finite set. The image of a curve in $(P,m)$ is contained in an algebraic curve or a point. The fixed-curve theorem bounds $P$ on these integral images, and $P\ge A^8 F^{12}$ then bounds both coordinates. This works even if $P$ is composite and $m$ is not squarefree. It rules out all of the exceptional subspaces and proves (1). [Fixed-curve theorem for arbitrary positive square divisors](59-curves-of-pell-digits.md#a-finite-set-of-trace-primes) · [Siegel's theorem over rings of \(S\)-integers, Bilu, §5.1](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=21)

## Three choices of monomials

Use the disjoint strips

$$
 E_{u,v}=\{0\le i<25,\ 0\le j<v\}
         \ \cup\ \{25\le i<25+u,\ 0\le j<16\}.
$$

They give $d=25v+16u$, $I=300v+400u+8u(u-1)$ and $J=25v(v-1)/2+120u$. For even $d$, $L=d(d-2)/4$. The limits in the table are used by fixing the strip size sufficiently large for the requested $\varepsilon$, before applying (1).

| Widths $(u,v)$ | $\lim I/L$ | $\lim J/L$ | Consequence for $F_S$, up to $T^\eta$ |
|---|---:|---:|---|
| $(0,2n)$ | $0$ | $2/25$ | $R_{S^c}^{2/25}$ |
| $(25n,16n)$ | $1/32$ | $1/50$ | $A^{1/32}R^{1/50}\le T^{1/800}$ |
| $(5n,4n)$ | $2/81$ | $2/81$ | $(AR)^{2/81}$ |

The height comparison $A^{25}R^{16}\le T\ll A^{25}R^{16}$ and $F>AR$ turn the first row into the stronger bound $F_{S^c}\gg T^{1/25-\eta}R^{7/25}$. For the third row use $T\le100F^{25}$, then choose $\eta$ sufficiently small. This gives all three stated estimates. The final exponent comparisons and exact strip polynomials have Lean proofs. The application of the Subspace Theorem and the general valuation argument above are written proofs. [Lean exponent comparisons](../lean/PellTraceExterior.lean)

The same calculation gives a criterion for another polynomial family. Suppose $\Theta\in\mathbf Q[A,R]$ has bidegree $(d_A,d_R)$ with $d_A,d_R>0$ and nonzero corner coefficient. Assume the positive integral rows under consideration have positive integer traces with fixed finite prime support, satisfy $T\asymp A^{d_A}R^{d_R}$, and meet every fixed algebraic curve in finitely many points. Let $G\in\mathbf Z[A,R]$ be primitive and irreducible, with nonconstant residue of $t$ and residue-field degree $h=[\operatorname{Frac}(\mathbf Q[A,R]/(G)):\mathbf Q(t)]<\infty$. Omit the finitely many rows on $G=0$. For every fixed finite $S$ and every $\varepsilon>0$, all sufficiently large remaining rows satisfy

$$
 |G(A,R)|_S \le T^{\,h/(4d_A d_R)+\varepsilon},
 \qquad |G(A,R)|_S \le (AR)^{\,h/(\sqrt{d_A}+\sqrt{d_R})^2}\,T^\varepsilon.
$$

Indeed the allowable monomials now have $i<d_A$ or $j<d_R$, and each successive quotient for the $G$-order has dimension at most $h$. In the two strips the dimension is $d_Av+d_Ru$, the leading exponent sums are $d_Ru^2/2$ and $d_Av^2/2$, and the sum of orders is at least $\sum_{\ell=0}^{d_Av+d_Ru-1}\lfloor\ell/h\rfloor$. Use the full archimedean factors $A^I R^J$ in (2), which permits common prime divisors with $G$. In the first estimate choose $d_Ru=d_Av$. In the second take $u/v\to\sqrt{d_A/d_R}$. This formulation makes the algebraic degree and the fixed-curve hypothesis explicit when testing other words.

The PARI/GP check constructs twelve explicit auxiliary forms over $\mathbf Q(t)$ with $F$-orders $0,0,1,1,\dots,5,5$. It verifies that the matrix of coefficients stays invertible at $t=0$ and $t=3/2$, and verifies the leading pairs of coefficients on both branches of each fiber by lifting through $F^6$. It also constructs the digit matrix independently and checks the strip counts and their limiting coefficients. [Reproducible finite example](../scripts/benchmark_trace_exterior.gp)

The three estimates also hold for the period-thirteen construction at $(A,R)=(a,-v)$ with positive even $a,v$ and $f=av-1$, replacing $F$ by $f=|1+AR|$. All finite-place valuations and archimedean monomial bounds use absolute values. In an unbounded sequence $av\to\infty$, Note 64 gives $T(a,-v)\asymp a^{25}v^{16}$ and $f\asymp av$. The integral Pell identity from Note 65 and $P\ge a^8f^{12}/16$ again exclude a fixed algebraic curve. These are all the sign and height inputs to (1) and the table. [Signed height window](64-the-second-period-nine-trace.md#the-absolute-bound-and-the-second-prime) · [Period-thirteen Pell identity](65-the-positive-period-thirteen-word.md)

For either family put $n=|1+AR|_{S^c}$ and fix an integer $k\ge1$. Define $E_k(n)=\prod_{p\mid n}p^{\max(v_p(n)-k,0)}$. The identity $v_p(n)=\min(v_p(n),k)+\max(v_p(n)-k,0)$ gives $n\le\operatorname{rad}(n)^k E_k(n)$. An estimate $E_k(n)\le T^{1/25-\delta}$ for one fixed $k$ and $\delta>0$ would therefore give $\operatorname{rad}(n)\ge T^{(\delta-\varepsilon)/k}$ eventually. Conversely, along any sequence with $\operatorname{rad}(n)=T^{o(1)}$, the proved exterior bound forces $E_k(n)\ge T^{1/25-o(1)}$ for **every** fixed $k$. The missing estimate concerns valuations of primes that change with the row.
