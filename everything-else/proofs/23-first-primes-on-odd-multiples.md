# First prime divisors on every odd multiple

Take any admissible pair $(r_1,s_1)$, write $r_1^4+s_1^4=D h_1^2$ with $D=2d$ squarefree, and set

$$
 E_D:y^2=x^3+D^2x,\qquad P=\bigl(D(r_1/s_1)^2,D^2r_1 h_1/s_1^3\bigr).
$$

For each positive odd $n$, $x(nP)/D$ is a positive rational square. Reduce its square root to lowest terms, order the numerator and denominator as $r_n>s_n$, and define $h_n$ from the same $D$. The reconstruction gives admissible pairs. Equality of numerator and denominator would give $x(nP)=D$ and $2nP=(0,0)$, impossible because $P$ has infinite order. [Proof of the parametrization and infinite order](20-counting-moving-primes.md)

**Theorem.** For **every** seed and **every** odd $n\ge3$, some prime $q\nmid 2D$ divides $h_n$ and divides no $h_j$ for positive odd $j<n$. It satisfies $q\equiv1\bmod8$ and $q\ge(2\sqrt n-1)^2$. More precisely, if $G_n$ is the product of the full prime powers in $h_n$ arising from these new good primes, then

$$
\left|\log G_n-2\widehat h(P)\,n^2\!\prod_{p\mid n}(1-p^{-2})\right|
\ \le\ \tfrac43\tau(n)+\log n .
$$

The constants are independent of the kernel and seed. The full sequence satisfies $\gcd(h_m,h_n)=h_{\gcd(m,n)}$ at odd indices. No prime dividing $d h_m$ divides $A_0(n)=r_ns_n(r_n-s_n)(r_n+s_n)/4$ at *any* odd index $n$. Thus the large product of first prime powers in $h_n$ contributes no prime to the four linear factors anywhere on this orbit.

The statements below give the arithmetic proof. Lean verifies the real inequalities used in the height argument and the subgroup implication used for cross-disjointness. [Lean companion](../lean/OddQuarticMultiples.lean) · [PARI/GP checks](../scripts/odd_quartic_multiples.gp)

## Exact local multiplicities

At $q\nmid 2D$, $q\mid h_n$ if and only if $nP$ reduces to one of the two order-two points with abscissa $iD$ or $-iD$, where $i^2=-1$ in the residue field. Indeed, when $q\mid h_n$, both coordinates of the primitive slope are units, its ratio has order eight, and the elliptic ordinate reduces to zero. Conversely such a reduction has unit abscissa and vanishing ordinate, which forces $q\mid h_n$. If this happens for any odd $n$, the order of $\bar P$ is $2a$ with $a$ odd, its unique involution is one of these two points, and occurrence is equivalent to $a\mid n$. All of $E_D[2]$ is rational modulo $q$, so $4a\mid\#E_D(\mathbf F_q)$. Hasse's bound gives $4a\le(\sqrt q+1)^2$ and $a<q$.

Lift the involution to the corresponding order-two point $T$ in $E_D(\mathbf Q_q)$. Near $T$, the ordinate is an integral local parameter with unit linear coefficient after translation by $-T$. The curve polynomial has a simple root at $x(T)$, and translation on the smooth integral elliptic curve preserves a parameter up to a unit. The formal logarithm is an isometry on the kernel of reduction at these odd primes. For every odd $b$, multiplication by $b$ fixes $T$ and multiplies the translated logarithm by $b$. It follows that

$$ v_q(h_{ab})=v_q(h_a)+v_q(b). \tag{1}$$

The abscissa is a unit at all these multiples, so the valuation of the ordinate is exactly that of $h_{ab}$, whichever way round the slope was ordered. [Formal logarithm, Silverman IV.6.4 and VII.2](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

At $q\mid d$, one has $q\equiv1\bmod8$. Untwist over $\mathbf Q_q(\sqrt D)$ to $y^2=x^3+x$. Its abscissa is $u^2$ and its ordinate is $\pm\sqrt D\,u\,h_n/s^2$ for the original reduced ratio $u$ with denominator $s$. Both numerator and denominator are $q$-units. With the local valuation normalized to give a uniformizer value one, the ordinate has valuation $1+2v_q(h_n)$. Reduction of $P$ is again one of the two nonzero-abscissa involutions, fixed by odd multiplication. The absolute ramification degree is two, so $1>2/(q-1)$ and the same formal logarithm is an isometry. Thus **at every ramified odd prime**

$$ v_q(h_n)=v_q(h_1)+v_q(n). \tag{2}$$

The prime 2 never divides $h_n$. Equations (1) and (2) give the asserted gcd identity prime by prime, including the case $q\mid(d,h_1)$.

## Primitive parts and the height estimate

For odd $n>1$ put $\Psi_n=\prod_{j\mid n}h_j^{\mu(n/j)}$. At a good prime of first odd index $a$, (1) gives a contribution $q^{v_q(h_a)}$ when $n=a$. At later indices its contribution is $q$ if $n/a$ is a positive power of $q$, and one otherwise, by Möbius inversion of $v_q$. Since $a<q$, any such later contribution must be the largest prime divisor of $n$. By (2), a ramified prime contributes just $q$ when $n$ is a power of $q$ and otherwise contributes one. Consequently

$$ \Psi_n/G_n \ \in\ \{1,P^+(n)\}, $$

where $P^+(n)$ is the largest prime factor. This is an integer identity for every seed, even when the displayed models have bad reduction at a prime of $h_1$.

For the archimedean estimate write $z=x/D=a/b>0$ in lowest terms, and $H=\max(a,b)$. On the untwisted curve the raw numerator and denominator of the doubled abscissa are $(a^2-b^2)^2$ and $4ab(a^2+b^2)$. Odd common divisors contradict coprimality, and if both $a,b$ are odd the second number has valuation exactly three at 2. Thus their gcd divides eight. Their maximum lies between $H^4/2$ and $8H^4$. For the lower bound use the first term when $\min(a,b)\le H/4$, and the second otherwise. Telescoping the doubling estimate gives

$$\bigl|\log H-2\widehat h\bigr|\le(\log16)/3.$$

At $nP$, the height of $z$ is $2\log r_n$. Also $\log h_n=2\log r_n-\tfrac12\log D+\tfrac12\log(1+(s_n/r_n)^4)$. Hence

$$\left|\log h_n-2n^2\widehat h(P)+\tfrac12\log D\right|
\le(\log16)/3+(\log2)/2<4/3.$$

The constant term in $\log D$ cancels under Möbius inversion at $n>1$. The sum of $\mu(n/j)j^2$ is the Jordan totient $n^2\prod_{p\mid n}(1-p^{-2})$. The bound on $\Psi_n/G_n$ now gives the theorem's error bound. For uniform positivity, $\widehat h(P)\ge\log5-(\log16)/6>1$, since every admissible seed has $r_1\ge5$. At odd $n$ the Euler product is at least $8/\pi^2>1/2$. Thus $\log G_n>n^2-\tfrac43n-\log n>0$ already at $n=3$. The asserted prime size follows by taking $a=n$ in Hasse's bound. The product for $G_n$ counts first occurrences with their multiplicities.

## Which primes can pay for the linear radical?

In $E_D(\overline{\mathbf F}_q)$ at any $q\nmid 2D$, the points of abscissa $D$ double to $(0,0)$. They and $(0,0),O$ form a cyclic subgroup $C$ of order four. A prime of $A_0(n)$ reduces $nP$ into $C$. A prime of $s$ or $r$ in the unsorted slope gives $O$ or $(0,0)$, and either $r-s$ or $r+s$ gives abscissa $D$. In contrast, a prime of $h_m$ reduces $mP$ to an involution outside $C$. If both events occurred, $mnP$ would belong to $C$ and equal that involution, since $n$ is odd. At $q\mid d$, $r_n/s_n$ has order eight for every $n$, so no linear mark vanishes. At 2, $d h_m$ is odd. This proves $\gcd(dh_m,A_0(n))=1$.

There is an exact description of the multiplicity problem left on a **fixed** odd-multiple orbit. Write $L_n$ for the odd part of $A_0(n)$, and $U_a$ for the product of $q^{v_q(L_a)-1}$ over odd primes $q$ whose first appearance in a linear mark is at index $a$. Then

$$
\prod_{a\mid n}U_a \ \mid\ \frac{L_n}{\operatorname{rad}L_n}
\ \mid\ n\prod_{a\mid n}U_a . \tag{3}
$$

Indeed at $q\mid L_n$, the possible indices are the multiples of the order $a$ of $\bar P$ modulo $C$, restricted to odd indices. Near $O$, the formal parameter has valuation $v_q(s)$ for the unsorted slope. Near $(0,0)$ it has valuation $v_q(r)$ after translation because the abscissa has a double zero and $v_q(x)=2v_q(r)$. At either point of abscissa $D$, $x-D$ is a parameter and its valuation is $v_q(r^2-s^2)$. In each case the indicated parameter measures $v_q(L_n)$. The reduction point lifts to torsion of order dividing four over $\mathbf Q_q$, since the relevant roots are simple at odd good $q$. An odd multiplier permutes these lifts inside $C$, and the translated formal logarithm gives $v_q(L_{ab})=v_q(L_a)+v_q(b)$ for odd $b$. The accumulated factors beyond first appearances therefore divide $n$, proving (3).

On this fixed curve, Siegel approximation at infinity and at 2 gives $\log L_n=4\log r_n+o(\log r_n)$ and the 2-part of $A_0(n)$ has logarithm $o(\log r_n)$. Also $\log r_n=n^2\widehat h(P)+O(1)$. It follows that finiteness of the exceptions at every positive loss **on this orbit** is equivalent to

$$\log U_n=o(n^2)\qquad(n\longrightarrow\infty,\ n\ \mathrm{odd}).$$

For the reverse implication in (3), divide the logarithmic divisor sum by $n^2$ and use the summable weights $1/j^2$ for $j=n/a$. Finitely many small $a$ contribute $o(1)$ as well. It remains to bound excess multiplicity already present the first time a prime divides a linear mark. Repeated lifting of previously seen primes costs at most the factor $n$ in (3). The reduction fixes a curve and a starting point; integer abc still quantifies over all admissible pairs. [Fixed-place height estimate](22-primes-of-the-quartic-square-factor.md) · [Integer equivalence](15-integer-abc-and-finite-exceptions.md)
