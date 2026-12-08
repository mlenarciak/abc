# First primes in the four linear factors

Start with a coprime odd pair $r_1>s_1>0$, $3\nmid r_1s_1$, and write $r_1^4+s_1^4=Dh_1^2$ with $D$ squarefree. On $E_D:y^2=x^3+D^2x$ take $P=(D(r_1/s_1)^2,D^2r_1h_1/s_1^3)$. For positive odd $n$, let $r_n,s_n$ be the ordered numerator and denominator of $\sqrt{x(nP)/D}$. Let $L_n$ be the odd part of $r_ns_n(r_n-s_n)(r_n+s_n)/4$. Every prime $q\equiv3\bmod8$ occurs in one of these four linear factors by index $(q+1)/4$. Changing the seed within a single orbit can give arbitrarily many new primes, each to arbitrarily high multiplicity, at any prescribed odd index. [Quartic parametrization, admissibility and local lifting](23-first-primes-on-odd-multiples.md)

## Exact contribution from previously seen primes

Write $T=(0,0)$, and let $C$ consist of $O,T$ and the two points of abscissa $D$, both of which double to $T$. For $q\nmid2D$, this is a Galois-stable cyclic subgroup of order four. A good odd prime divides $L_n$ exactly when $n\bar P\in C(\mathbf F_q)$. In the original unsorted slope, a pole or zero gives $O$ or $T$, respectively. A ratio $1$ or $-1$ gives abscissa $D$. Conversely, these reductions imply the corresponding mark vanishes. No odd prime of $D$ divides any $L_n$, since the ratio there has order eight.

Let $a_q$ be the order of the class of $\bar P$ in $E_D(\mathbf F_q)/C(\mathbf F_q)$. A prime occurs at an odd index precisely when $a_q$ is odd, and its first index is then $a_q$. The subgroup $C(\mathbf F_q)$ has size $2$ or $4$ according as $2D$ is a quadratic nonresidue or residue. Thus $a_q\mid\#E_D(\mathbf F_q)/|C(\mathbf F_q)|$ and $a_q<q$. Indeed Hasse gives $\#E_D(\mathbf F_q)<2q$ for $q\ge7$. At $q=3$ the group has order 4. At $q=5$ it has full rational 2-torsion and hence order at most 8.

At $q\mid L_a$ with $a=a_q$, the local valuation law is $v_q(L_{ab})=v_q(L_a)+v_q(b)$ for odd $b$. The reduction point lifts to the corresponding $q$-adic point of order dividing four because $q$ is odd and the curve has good reduction. At $O$ the formal parameter measures the slope denominator. At $T$, translation by $T$ changes $x$ to $D^2/x$ and measures the numerator. At either point of abscissa $D$, $x-D$ is an integral parameter since the ordinate is a unit. The formal logarithm after translation gives the valuation law in all three cases. [Local proof and the fixed-orbit finiteness criterion](23-first-primes-on-odd-multiples.md)

Define $U_a=\prod_{a_q=a}q^{v_q(L_a)-1}$. Since $q\nmid a_q$, the bounds in (3) of the preceding proof have the exact refinement
$$
 \frac{L_n}{\operatorname{rad}(L_n)}
   =\left(\prod_{q\mid\gcd(n,L_n)}q^{v_q(n)}\right)
     \prod_{a\mid n}U_a .
$$
The same valuation law gives $\gcd(L_m,L_n)=L_{\gcd(m,n)}$ for odd $m,n$. If $G_n=\prod_{a_q=n}q^{v_q(L_n)}$, then for $n>1$
$$
 \frac{\prod_{j\mid n}L_j^{\mu(n/j)}}{G_n}\in\{1,P^+(n)\}.
$$
Indeed a previously seen prime contributes one factor $q$ exactly when $n=a_qq^k,\ k\ge1$, by Möbius inversion of $v_q(b)$. Then $q$ is the largest prime divisor $P^+(n)$.

## Exact normalization of the global weight

The preceding identities give an exact expression for the **global weight** at every seed and odd index. Put $A=A_0(n)=r_ns_n(r_n-s_n)(r_n+s_n)/4$, $w=v_2(A)$, $J=\operatorname{rad}(A)$, $W_n=J\sqrt D$, and $C_n=\prod_{q\mid\gcd(n,L_n)}q^{v_q(n)}$. Since $w\ge1$ and $J=2\operatorname{rad}(L_n)$,

$$
\frac{r_n^4}{W_n}
 =\frac{r_n^4}{A}\,2^{w-1}\,
   \frac{C_n}{\sqrt D}\prod_{a\mid n}U_a .
$$

Both the archimedean factor $r_n^4/A$ and the dyadic factor $2^{w-1}$ matter when the seed varies. For example take $n=1$, $s=1$, $r=2^{2k}+1$, $k\ge1$. These seeds are admissible and the product of those two factors is exactly $r^3/(r+1)$. Omitting them loses a term tending to $2$ after division of its logarithm by $\log r$. The fixed-curve approximation estimates in the preceding note have constants depending on the curve. [Height and normalization checks](../scripts/odd_quartic_multiples.gp)

## Occurrences of primes congruent to three modulo eight

Take $q\equiv3\bmod8$. It is good because every odd prime dividing $D$ is $1\bmod8$. The character sum for $y^2=x^3+D^2x$ cancels in pairs $x,-x$, giving $\#E_D(\mathbf F_q)=q+1$. Its only rational involution is $T$. Put $j=(q+1)/4$, which is odd. The point $j\bar P$ has order dividing four. If the order is four, its double is $T$, so the duplication formula forces its abscissa to be $D$ or $-D$. The rational $x(jP)/D$ is a square and $-1$ is a nonsquare modulo $q$, so the abscissa is $D$. The squareclass identity follows from the two-isogeny descent homomorphism, which sends $P$ to $[D]$ and thus sends every odd multiple to $[D]$. Hence $j\bar P\in C(\mathbf F_q)$ and
$$
 a_q\mid (q+1)/4 .
$$
If $(D/q)=+1$, the prime divides the numerator or denominator of the slope at the hit. If $(D/q)=-1$, it divides the sum or difference. Indeed the first case of divisibility requires $D$ square modulo $q$ by the quartic equation, while the second requires $D/2$ square, and $(2/q)=-1$. [Silverman, *The Arithmetic of Elliptic Curves*, X.4, descent via two-isogeny](https://doi.org/10.1007/978-0-387-09494-6)

Consequently the union of the odd linear prime supports contains a set of primes of natural density $1/4$. More quantitatively, every $q\equiv3\bmod8$ up to $4X-1$ occurs by index $X$. The prime number theorem in arithmetic progressions gives
$$
 \log\operatorname{rad}\!\left(\prod_{\substack{n\le X\\n\ {\rm odd}}}L_n\right)
 \ge (1-o(1))X .
$$
This counts primes across the orbit. Their valuations at first occurrence need not be one.

## Prescribing high multiplicities at a first index

Fix the seed. Local approximation at infinity and at 2 gives $\log L_n=4\widehat h(P)n^2+o_P(n^2)$ along odd $n$. Möbius inversion and the preceding quotient give
$$
 \log G_n=4\widehat h(P)n^2\prod_{\ell\mid n}(1-\ell^{-2})+o_P(n^2).
$$
For the error, write the original error as $e(j)=o_P(j^2)$. The absolute transformed error divided by $n^2$ is bounded by the sum of $\lvert e(n/k)\rvert/(n/k)^2$ with weights $1/k^2$ for $k\mid n$. Summability gives convergence to zero, and $\log P^+(n)\le\log n$. Since the seed is nontorsion and the odd Euler product is bounded below, every sufficiently large odd index has a first linear prime. The threshold may depend on the seed. [Fixed-place height estimate](22-primes-of-the-quartic-square-factor.md)

Fix any positive odd index $N$ and any positive integers $e_1,\ldots,e_k$. Choose successive large odd primes $p_i\nmid N$ so that each index $Np_i$ has a first linear prime $q_i$. Take each $p_i$ larger than $N$ and all previously chosen primes. Since $q_i>Np_i$, the $2k$ primes are distinct and coprime to $N$. Set
$$
 M=\prod_{i=1}^{k}p_iq_i^{e_i}.
$$
The sorted slope at $MP$ is another admissible seed with the same $D$. Its linear sequence satisfies $L'_j=L_{Mj}$ for odd $j$. Sorting the ratio and choosing a positive ordinate may replace $MP$ by its negative, by $MP+T$, or by their combination. Translation by $T$ reciprocates the squared slope, and odd multiplication preserves $T$, so these choices give the same four-mark product.

The first index of $q_i$ on this new orbit is $Np_i/\gcd(Np_i,M)=N$. Its valuation there is exactly
$$
 v_{q_i}(L'_N)=v_{q_i}(L_{Np_i})+e_i\ge1+e_i .
$$
Thus the new seed realizes all the prescribed excesses simultaneously, even with $N=3$. The extra log mass supplied by reindexing is $\sum_i e_i\log q_i\le\log M$. Along the original fixed orbit, $\log r_M=M^2\widehat h(P)+O(1)$, so $\log M=\tfrac12\log\log r_M+O_P(1)$. The original first valuations $v_{q_i}(L_{Np_i})$ form a separate contribution. The construction imposes no power-sized lower bound on their excess and leaves open the fixed-orbit estimate $\log U_n=o_P(n^2)$.

For $(r_1,s_1)=(5,1)$, the primes 83 and 131 first occur at indices 21 and 33. With $M=7\cdot11\cdot83^4\cdot131^3$ they both first occur at relative index three, with exact valuations five and four. The checker verifies both large-index valuations directly over the corresponding local fields. [Finite-field and valuation replay](../scripts/first_linear_primes.gp)
