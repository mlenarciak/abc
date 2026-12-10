# Algebraic curves of continued-fraction digits

Fix a half-period length $k\ge1$. On a benchmark row put $x=29^{227+256j}$, $U=13x$, $p^2m=U^2+1$ and $p^4\ge x^3$, with $p$ prime. Let $(a_1,\ldots,a_k)$ be the positive digits of the first half of the interior palindrome of the ordinary period of $\sqrt m$.

**Theorem.** Each fixed algebraic curve in the affine space of these $k$ digits contains the digit tuples of only finitely many benchmark rows. In particular every infinite set of exceptions with a fixed period length would have Zariski closure of dimension at least two in digit space. For $k>2$ this still allows a fixed surface. The theorem gives no effective cutoff.

Note 46 already excludes fixed curves in the pair $(p,m)$. The extra step here is to recover the initially unspecified integer part $t=\lfloor\sqrt m\rfloor$ on a curve of digits. In particular one may prescribe just the digits, leaving both $m$ and $t$ free. [Earlier plane-curve theorem](46-fixed-polynomial-cutoff.md#no-fixed-curve-contains-an-unbounded-sequence-of-rows)

## A finite set of trace primes

The plane-curve argument admits the following version. Fix a finite set of rational primes $S_0$. On a fixed algebraic curve of pairs $(Y,M)$ the **positive square divisors $Y$ are bounded** among positive integral triples
$$
                       MY^2=1+U^2
$$
for which all prime factors of $U$ belong to $S_0$. The assertion permits unbounded traces at fixed $Y$.

Indeed suppose $Y\to\infty$. On an irreducible component containing infinitely many such rows, both $Y$ and $f=MY^2-1$ are nonconstant. Remove the zeros of $f$. After a finite extension and the addition of finitely many primes, the rows lift to $S$-integral points on the normalization, as in Note 46. By Siegel's theorem this curve has genus zero and at most two geometric points at infinity. The nonconstant unit $f$ has both a zero and a pole there. Thus the normalized open curve is a multiplicative group after a finite extension, and $f=\lambda z^h$ for $h>0$ in a suitable coordinate. The Laurent identity $MY^2=1+\lambda z^h$ has squarefree right side, so $Y=\mu z^r$ for some nonzero integer $r$. Consequently $Y^h=\kappa U^{2r}$ at our rows. Evaluating at one row shows $\kappa=A/B$ is rational and nonzero. Since $\gcd(Y,U)=1$, clearing denominators gives $Y^h\mid A$ for either sign of $r$, a contradiction. [Bilu, §5.1, Siegel's theorem](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=21) · [Lean divisibility and separability lemmas](../lean/SUnitSquareCurves.lean)

## Recovering the integer part from the digits

Let $H$ be the digit matrix of the half-word and put
$$
 HH^{\mathsf t}=\begin{pmatrix}P&D\\D&C\end{pmatrix}.
$$
The entries are integral polynomials in the digits, and $PC-D^2=1$. At an exceptional row $P=p$, $U=tP+D$, and $2tD+C=P(m-t^2)$. In particular $CD-2t\in P\mathbf Z$. Also $P\to\infty$ on an infinite sequence of distinct benchmark rows and $0<t/P<U/P^2\le13/\sqrt{x}\to0$. In the proof it suffices that $U$ has fixed finite prime support, $P\to\infty$, and $t=o(P)$. [Pell convergent on the benchmark](51-short-negative-pell-periods.md) · [Residue identities in Lean](../lean/PellDigitCurves.lean)

Suppose infinitely many rows lie on a fixed digit curve. Infinitely many digit tuples occur because $P$ is a polynomial in the digits. Take a geometrically irreducible component containing infinitely many rational tuples. It is defined over $\mathbf Q$, since a different Galois conjugate would intersect it only finitely often. Omit singular points. The normalization has infinitely many integral points after inverting finitely many primes. Siegel's theorem gives genus zero and at most two geometric punctures on the smooth completion. A smooth rational tuple gives a rational point on the completion, so it is $\mathbf P^1$ over $\mathbf Q$. There is at least one puncture since $P$ is nonconstant. [Zannier, introduction, conditions (i) and (ii)](https://link.springer.com/article/10.1007/s00209-022-03030-7)

We will use a stronger denominator fact. For any *fixed* regular function $z$ on the affine normalization over a number field $K$, some positive integer $h$ makes $h z$ an algebraic integer at every one of the integral digit tuples under consideration. Indeed $z$ satisfies a monic polynomial over $K[a_1,\ldots,a_k]$. Clearing all fixed coefficient denominators in the monic equation for $hz$ gives the assertion.

*With one puncture*, choose a rational coordinate $z$ with its pole there. The digits, $P$ and $CD$ are polynomials in $z$. Divide $CD$ by $P$ to get $CD=P A+R$ with $\deg R<\deg P$. At integral tuples, $A$ has bounded denominator, and $(2t-R)/P$ differs from $A$ by an integer. It tends to zero since $R/P\to0$. Hence $2t=R$ on all sufficiently large rows in the sequence.

*With two rational punctures*, choose a rational coordinate with its zero and pole at them. Both $z$ and $1/z$ have fixed denominators, giving only finitely many rational values for $z$.

*With conjugate punctures*, let $K$ be their quadratic field and $\sigma$ its nontrivial automorphism. In a rational parameter $w$ take $z=(w-\rho)/(w-\sigma\rho)$, so $\sigma(z)=1/z$. Both $z$ and $z^{-1}$ have bounded denominators. In the imaginary quadratic case their values at rational tuples have modulus one and belong to a fixed fractional ideal, hence are finite in number. In the real quadratic case an infinite sequence has a subsequence with $|z|\to\infty$ at one embedding, exchanging the punctures if needed. Otherwise both embeddings would be bounded in a fixed lattice.

The functions $P$ and $CD$ are Laurent polynomials invariant under the involution $F(z)\mapsto F^\sigma(1/z)$. Write the polynomial part of the expansion of $CD/P$ at infinity as $\sum_{j=1}^s b_j z^j+b_0$. Set
$$
 A(z)=\sum_{j=1}^s\big(b_j z^j+\sigma(b_j)z^{-j}\big).
$$
This invariant Laurent polynomial has rational values of fixed denominator at our tuples. Also $CD/P-A=b_0+O(|z|^{-1})$. Thus $(CD-2t)/P-A$, which lies in a fixed rational lattice $h^{-1}\mathbf Z$, tends to $b_0$. A convergent sequence in that lattice is eventually constant. It follows that $b_0$ is rational and $2t=CD-P(A+b_0)$ eventually. In particular an irrational $b_0$ rules out $t=o(P)$ on that end even with unrestricted trace primes.

In each surviving case $t$ agrees along the sequence with a fixed rational function on a curve. Its image under $(P,((tP+D)^2+1)/P^2)$ therefore satisfies a fixed nonzero polynomial relation in $(P,m)$. Coefficients in a number field suffice, or one may multiply Galois conjugates to get rational coefficients. The plane-curve result above contradicts $P\to\infty$. This proves the theorem.

## A conic of period-nine digits

Take $a+b\sqrt2=(3+2\sqrt2)^j$ for $j\ge1$ and the half-word $(a,1,1,b)$. Write $z=a+b\sqrt2$. Direct polynomial division over $\mathbf Q(\sqrt2)$ gives
$$
  CD/P=z+2\sqrt2-1+O(1/z).
$$
Here $z+1/z=2a\in\mathbf Z$. Hence the fractional part of $2t/P$ tends to $2\sqrt2-2$ at every admissible positive representative of the congruence. In particular $\liminf t/P\ge\sqrt2-1$. This excludes a concrete conic of growing pairs of digits without any support condition on the trace. For the larger two-parameter family with these two middle digits fixed, the uniform estimate in Note 58 also applies. The conic computation gives a stronger bound on this specific family. [Exact polynomial division and integer examples](../scripts/benchmark_digit_curves.gp) · [Removing the two outer digits](58-middle-pell-continuant.md)
