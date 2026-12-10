# A gap for the gcd of a benchmark row and a sum of units

Write $x=29^b$ and $F_b=1+169x^2$. The following theorem holds on **all** rows $b\ge1$. It gives a restriction on a large square divisor and its cofactor even when their prime factors vary.

**Theorem.** Fix a finite set $S$ of rational primes, an integer $k\ge1$, and $C,\epsilon>0$. There are $\eta>0$ and $b_0$ such that the following holds for $b\ge b_0$. Let $A\ne0$ be a rational integer with a representation
$$
 A=\sum_{i=1}^{k} c_i u_i,\qquad
 u_i\in\mathbf Z[S^{-1}]^\times,\quad h(u_i)\le C\log x,\quad h(c_i)\le\eta\log x .
$$
Here $c_i$ are rational and $h(a/d)=\log\max(|a|,d)$ for a reduced fraction with $d>0$, with $h(0)=0$. Then $G=\gcd(F_b,|A|)$ satisfies
$$
 \min\{G,F_b/G\}<x^\epsilon.
$$
The constants are ineffective. The number of terms and the set of permitted primes in the **summands** are fixed. The integer $A$, its divisors, and their prime factors can all vary.

In particular, for fixed $\kappa>0$ the additional bound $|A|\le x^{2-\kappa}$ forces $G<x^\epsilon$ for any prescribed $\epsilon>0$. Indeed $F_b/G\ge F_b/|A|>x^\kappa$, and one can use the theorem with the smaller of $\kappa$ and $\epsilon$.

## Consequences for an exceptional prime and its cofactor

Suppose $p$ is prime, $p^2\mid F_b$, and $p^4\ge x^3$. Put $m=F_b/p^2$. Then $p\ge x^{3/4}$, $p\le14x$, and $m\le170\sqrt{x}$. Fix any integer base $g\ge2$.

* The number of nonzero base-$g$ digits of $p$ tends to infinity along any infinite exceptional sequence. Indeed, a bounded number of digits would express $A=p$ as a bounded sum with terms $u_i=g^{e_i}\le14x$ and fixed bounded digit coefficients. Both $G=p$ and $F_b/G=mp$ are at least $x^{3/4}$.
* For every $\delta>0$ and every fixed digit count, there are only finitely many exceptional rows with $m\ge x^\delta$ and at most that many nonzero digits in $m$. Take $A=m$. Here $G=m$ and $F_b/G=p^2\ge x^{3/2}$. Consequently an infinite exceptional sequence with boundedly many digits in $m$ would satisfy $\log m/\log x\to0$ and $\log p/\log x\to1$.
* Any integer $A$ divisible by $p$ exactly once has both $G$ and $F_b/G$ divisible by $p$. For fixed $k,C,S$ this excludes every such $A$ from the theorem's representations for sufficiently small $\eta$ and all sufficiently large $b$. An offset of absolute value $\le x^\eta$ can be included as one more coefficient with unit $1$, so the exclusion extends to subpower-sized errors. The two-term integer $F_b$ itself realizes the endpoint $G=F_b$.

Thus a cofactor of size at least a fixed power of $x$ must have increasing digit count in every fixed base. The theorem leaves open cofactors of this size with many digits and cofactors of subpower size.

**All sparse multiples up to a power of $x$.** Fix $C,\delta>0$ and an integer $r\ge1$. For every sufficiently large $b$ and every divisor $d\mid F_b$ with $d\ge x^\delta$, every positive multiple $A\le x^C$ of $d$ with at most $r$ nonzero base-29 digits is divisible by $F_b$. Thus within this whole set of integers the multiples of $d$ coincide exactly with the multiples of $F_b$.

**Exact least multiple.** For $r\ge3$ the least positive multiple of any such $d$ with at most $r$ nonzero base-29 digits is **exactly $F_b$**. Apply the preceding result with $C=3$, for which $F_b\le x^3$ eventually. In particular $p$ and $p^2$ have the same least such multiple on every sufficiently large exceptional row. This also applies to $m$ whenever $m\ge x^\delta$, even when its prime factors vary. The upper witness is
$$
 F_b=1+24\cdot29^{2b}+5\cdot29^{2b+1}.
$$
For a fixed base $g$ multiplicatively independent of 29, including 2 or 10, there is a stronger lower bound. For each fixed $C>0$ and $r\ge1$, no positive multiple of $d$ with at most $r$ nonzero base-$g$ digits is $\le x^C$ once $b$ is sufficiently large. These assertions about positive multiples are uniform in $d$.

On the three benchmark rows $b=227,483,739$, an exact check uses every divisor $F_b/i$ with $2\le i\le200$ and $i\mid F_b$. Among their 296 positive multiples below $F_b$ none has at most three nonzero base-29 digits. Between $F_b$ and $30F_b$ inclusive the check counts 8,974 multiples over the same list of divisors, with repetitions across divisors. All 130 three-or-fewer-digit hits are divisible by the full row. [PARI/GP check](../scripts/benchmark_sparse_digits.gp)

The three digits in the base-29 witness are necessary on any polynomial height budget. For every fixed $C>0$ and all sufficiently large $b$, no positive multiple of such a $d$ with one or two nonzero base-29 digits lies below $x^C$.

To turn this into full finiteness via sparse multiples, it would suffice to construct, for some fixed $r,C$, a positive bounded-digit multiple $A\le x^C$ of every sufficiently large exceptional $p$ with $F_b\nmid A$. For instance it would suffice to find one below $F_b$. The digit positions and coefficients allow only $O_{r,C}((\log x)^r)$ candidates. The inequality $p\ge x^{3/4}$ leaves direct pigeonholing far short of forcing a coincidence modulo $p$. No such construction is established here.

## The fixed primes in a row

For every fixed finite set $S'$, the part of $F_b$ supported on $S'$ is $x^{o(1)}$ as $b\to\infty$. At 2 the valuation is one, and neither 13 nor 29 divides $F_b$. At any other fixed $\ell$, an unbounded valuation requires proximity in $\mathbf Z_\ell$ to one of the two simple roots $\rho$ of $1+169X^2$. If there are no roots the valuation is bounded, by compactness. Near either root the other factor is a unit up to a fixed scalar. A bound $|x-\rho|_\ell\le x^{-\alpha}$ with fixed $\alpha>0$ is possible only finitely often. Apply the $p$-adic Subspace Theorem to $(x,1)$, with the forms $(X,Y)$ at infinity and 29, and $(X-\rho Y,Y)$ at $\ell$. The first two products cancel, the height is $x$, and a rational line contains at most one such point. Summing over the fixed places proves the assertion. [Bilu, Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)

## Why the coefficient 13 matters

In a Laurent polynomial ring over $\mathbf Q$, let $T$ be a coordinate corresponding to a primitive character of a split torus. If $d\ge1$, $a\in\mathbf Q^\times$ and $d\mid v_{13}(a)$, then
$$
 B(T)=1+(13a)^2T^{2d}
$$
is irreducible in the rational Laurent ring. To see this, write $v_{13}(a)=dh$ and replace $T$ by the scaled variable $13^hT$. The adjusted coefficient $a'=a/13^{dh}$ is a 13-adic unit. Over $\mathbf Q(i)$ the reciprocal polynomial factors as
$$
 Z^{2d}+(13a')^2=(Z^d-i13a')(Z^d+i13a').
$$
Each factor is Eisenstein at a Gaussian prime above 13, since 13 is unramified in $\mathbf Q(i)$. For any root $z$, $z^d/(13a')=\pm i$, so $\mathbf Q(z)$ contains $\mathbf Q(i)$ and has degree $2d$ over $\mathbf Q$. Irreducibility survives adjoining independent Laurent variables and inverting coordinates.

Lean proves irreducibility over $\mathbf Q$ of both univariate polynomials for every $d>0$ and nonzero $a$ with $d\mid v_{13}(a)$. Its proof uses the norm and a square root of $-1$ in $\mathbf Q_{13}$. The Laurent-ring argument, gcd estimates and sparse-multiple conclusions are written proofs. [Univariate Lean theorems](../lean/BenchmarkTorusBinomial.lean)

The square on the coefficient alone would give a false generalization. For $x=t^2$ and coefficient $2$ in place of $13$, the identity
$$
 1+4t^4=(2t^2-2t+1)(2t^2+2t+1)
$$
gives two sparse divisors of order $x$ even at $t=29^n$. The arithmetic tests check this example and compute irreducibility over $\mathbf Q$ for 108 choices with positive, zero, and negative rescaling exponents. [Finite arithmetic controls](../scripts/benchmark_sparse_digits.gp)

## Proof for all sparse multiples up to a power of $x$

Suppose that along infinitely many rows there are candidates $0<A\le x^C$ with at most $r$ nonzero base-29 digits, $\gcd(A,F_b)\ge x^\delta$, and $F_b\nmid A$. Pass to fixed digit coefficients. The coordinates $x,29^{e_1},\ldots,29^{e_k}$ have heights $O_C(\log x)$, since each digit term is positive and at most $A$. Initially take these coordinates on a split torus, with polynomials $B=1+169X^2$ and $P$ the digit sum. Use only the places $S=\{\infty,29\}$. In the following descent, a translate means a translate of a connected subtorus that contains infinitely many of the rows.

On each translate take an actual row as origin. Its coordinates are powers of 29. The saturated character lattice of a connected subtorus allows a monomial parametrization whose inverse coordinates are integer-exponent monomials in the original coordinates divided by the origin. Hence the parameter values on all the rows are also powers of 29. In these coordinates $X=x_0T^e$ with $x_0$ a power of 29, $T$ a primitive character and $e\ge1$; a constant $X$ would allow only one $b$. The restricted $B$ is irreducible over $\mathbf Q$ by the preceding argument. Both $B$ and $P$ have Laurent coefficients in $\mathbf Z[1/29]$.

If $B\mid P$ in the rational Laurent ring, then $P/B$ has coefficients in $\mathbf Z[1/29]$. Indeed $B$ has constant coefficient one in $T$, so division from the lowest exponent uses only additions and multiplications by $(13x_0)^2$. Evaluating gives $A/F_b\in\mathbf Z[1/29]$. As $F_b\equiv1\bmod29$, this forces $F_b\mid A$, contradicting the choice of $A$.

Otherwise $B,P$ are coprime. Clear Laurent exponents by monomials, which are units outside $S$. The fixed-polynomial gcd theorem bounds their logarithmic gcd outside $S$ by any prescribed positive multiple of the maximum coordinate height away from finitely many proper translates. Here the gcd outside $S$ is the entire gcd since $29\nmid F_b$. A constant polynomial after clearing exponents contributes only a bounded gcd. In dimension one, Bézout's identity for coprime univariate polynomials bounds the gcd outside $S$ by a fixed constant. Choose a sufficiently small multiple of the height bound, restrict to a proper translate containing infinitely many rows and repeat. Each restriction reduces dimension. This contradiction proves the assertion simultaneously for every eligible $d$, since $d\mid A$ would give $\gcd(A,F_b)\ge d$. [Corvaja–Zannier–Levin, arXiv statement in Levin–Wang, Theorem 1.12(a), p. 6](https://arxiv.org/pdf/1903.03876#page=6)

For base $g$ multiplicatively independent of 29, take $S$ to include the prime divisors of $29g$. Any character relation on a translate carrying infinitely many rows has zero exponent on $x$. Indeed, dividing its values at rows $b\ne b'$ would otherwise give $29^{u(b-b')}g^v=1$ with $u\ne0$. Such a translate thus splits as the full $X$ torus times a translate in the digit coordinates. The polynomial $1+169X^2$ and any nonzero digit sum in the other coordinates stay coprime. The fixed-prime estimate makes the gcd outside $S$ at least $x^{\delta-o(1)}$. If $A\le x^C$ the term heights are $O_C(\log x)$, and the same descent gives a contradiction for every fixed $C$.

## An effective lower bound on the gap between two digits

Suppose $d\mid F_b$ also divides a positive base-29 integer with precisely two nonzero digits at positions differing by $k\ge1$. Removing the common power of 29 leaves $a_0 29^k+c_0$, where $1\le a_0,c_0\le28$. Put $h=\gcd(a_0,c_0)$, $a=a_0/h$, $c=c_0/h$, and $d'=d/\gcd(d,h)$. Then $d'\mid a29^k+c$, and $a,c,13,29$ are units modulo $d'$. With
$$
 K=169\cdot29\cdot28,\qquad
 C_0=\max\{(\log 2+2\log K)^2,\ 144\log13\log29\},
$$
we have the explicit bound
$$
                 (\log d')^2\le C_0(2b+k+1).
$$
In particular, $d\ge x^\delta$ forces $k\gg\delta^2b^2$ for sufficiently large $b$ with an effective absolute implied constant. The size of such a two-digit multiple is therefore at least $\exp(c_1\delta^2b^2)$ for an effective $c_1>0$. A single digit can account only for $d\le28$.

If $c/a$ has a prime in its support other than 13, this prime also differs from 29. Put $L=\lceil\sqrt{2b+k+1}\rceil$. For $(i,j)\in[0,L]^2\cap\mathbf Z^2$, place $2bi+kj$ in bins by its integer quotient on division by $L$. There are at most $2b+k+1$ bins. Two pairs in one bin give differences $u,v$, not both zero, and $w=2bu+kv$, all of absolute value at most $L$. Modulo $d'$ we have
$$
 29^w=(-1/169)^u(-c/a)^v.
$$
This cannot be a rational identity. Taking the valuation at the prime other than 13 and 29 first gives $v=0$, then at 13 gives $u=0$. Clearing denominators bounds $d'\le 2K^L$, by bounding the numerator and denominator of the ratio separately. This proves the claimed estimate in this case.

The remaining ratios are $1,13,1/13$. For $d'>2$, they give $\operatorname{ord}_{d'}(29)\le4(b+k)$. For ratio 1 use $29^k=-1\bmod d'$. For ratio $13$ or $1/13$, use $13^229^{2b}=-1\bmod d'$ to obtain $29^{2(b+k)}=-1$ or $29^{2(b-k)}=-1$ respectively. In the last case $b=k$ would force $d'\le2$. On the other hand, $13^4=29^{-4b}\bmod d'$ gives $|\langle13,29\rangle|\le4\operatorname{ord}_{d'}(29)$. The positive integers $13^i29^j$ with $0\le i\le\log(d')/(3\log13)$ and $0\le j\le\log(d')/(3\log29)$ are distinct and below $d'$. Counting them gives $(\log d')^2\le36\log13\log29\operatorname{ord}_{d'}(29)$, which finishes the remaining cases. The estimate for $d'\le2$ is immediate.

## Proof of the gcd bound

Suppose the theorem failed for fixed $S,k,C,\epsilon$. Successively take $\eta=1/n$ and increasingly large exponents giving failures. This gives a sequence with each $h(c_i)=o(\log x)$, $G\ge x^\epsilon$ and $F_b/G\ge x^\epsilon$. Enlarge $S$ by 29 and write $z=(x,u_1,\ldots,u_k)$.

For every fixed character $e\in\mathbf Z^{k+1}$, the ratio $h(z^e)/\log x$ is bounded. Pass to a diagonal subsequence on which all these countably many ratios converge. The characters with zero limit form a saturated sublattice, by subadditivity of height and $h(v^j)=|j|h(v)$. Extend a basis of that sublattice to an integral basis of the full character lattice. This gives coordinates $s$ with heights $o(\log x)$ and remaining coordinates $y$ for which every fixed nonconstant character has strictly positive limiting height ratio. All coordinates are rational $S$-units.

Express $x=aT^d$, where $a$ is a monomial in $s$, $d\ge1$, and $T$ is a primitive character in the $y$ coordinates. The character is nonconstant because $h(x)=\log x$. By a further fixed integral change of basis make $T$ the first $y$ coordinate. The maximum of the $y$ heights is comparable to $\log x$. Crucially,
$$
 v_{13}(a)=-d\,v_{13}(T),
$$
because $x$ is a power of 29. The irreducibility result therefore holds on *every row*, even if 13 belongs to $S$.

Write $P(y)=\sum c_i u_i$ by incorporating all monomials in $s$ into its coefficients. These rational coefficients have heights $o(\log x)$ and its Laurent exponents belong to a fixed finite set. Put $B(y)=1+(13a)^2T^{2d}$; the values of $P,B$ are $A,F_b$. On an infinite subsequence either $B\mid P$ in the rational Laurent ring at every row, or $P$ and $B$ are coprime at every row.

**Divisibility.** If $P=BQ$, the coefficients of $Q$ have heights $o(\log x)$ and the number of these coefficients is bounded. In detail, shift $P$ by a power of $T$ to make its lowest exponent zero. Because the constant term of $B$ is one, the shifted quotient also has lowest exponent zero. With $c=(13a)^2$, its coefficients in the variable $T$ satisfy $q_j=p_j-cq_{j-2d}$, starting with $q_j=0$ for $j<0$. These are bounded-length sums with bounded Laurent support in the other variables. Restoring the shift establishes the claim. Clearing all rational coefficient denominators therefore takes an integer $D$ with $\log D=o(\log x)$. At the point $y$, $D A/F_b$ is $S$-integral. In lowest terms the denominator of $A/F_b$ is $F_b/G$. Its part outside $S$ divides $D$, and its part inside $S$ is $x^{o(1)}$ by the fixed-prime estimate. This contradicts $F_b/G\ge x^\epsilon$.

**Coprimality.** Multiply $P$ by a Laurent monomial to obtain a polynomial free of coordinate factors. This preserves all valuations outside $S$ at $y$. Rationally coprime polynomials here are also relatively prime after extending scalars: conjugates of any common irreducible factor would yield a rational common factor after normalization. If the cleared polynomial is constant, its numerator of height $o(\log x)$ bounds the gcd outside $S$, already a contradiction. Otherwise pass to a subsequence of constant positive polynomial degrees. The moving-polynomial gcd theorem of Grieve and Wang applies to the two coprime polynomials, whose coefficient heights are $o(\max_i h(y_i))$. Either their logarithmic gcd outside $S$ is smaller than $\alpha\max_i h(y_i)$ on a subsequence, for any fixed $\alpha>0$, or some fixed nonconstant character of $y$ has height $o(\max_i h(y_i))$ on a subsequence. The first alternative contradicts $\log G\ge\epsilon\log x$ for sufficiently small $\alpha$, since the part of $F_b$ in $S$ has negligible logarithm. The choice of the $y$ coordinates excludes the second. [Grieve–Wang, Theorem 3.1, p. 11, and (3.35)–(3.36) in its proof](https://arxiv.org/pdf/1902.09109#page=11)
