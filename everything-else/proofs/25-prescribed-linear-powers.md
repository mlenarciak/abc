# Prescribed depth at the first linear hit of index three

For every integer $e\ge1$ there is an admissible seed $(r,1)$, $r\le6\cdot11^{e+1}$, such that $11\nmid 2D A_0(1)$ and $v_{11}(r_3+s_3)=v_{11}(A_0(3))=e$. Here $D=\operatorname{sf}(r^4+1)$ and $A_0(n)=r_ns_n(r_n-s_n)(r_n+s_n)/4$. Thus $11^{e-1}\gg r_3^{1/9}$ in the excess already present at the first odd index. The subscript 3 is fixed while the seed varies.

For $t=a/b$ in lowest terms, direct tripling on $y^2=x^3+x$ with $x=t^2$ gives the square of the signed quotient $N(t)/G(t)$, where

$$N=t(t^8-6t^4-3),\qquad G=3t^8+6t^4-1.$$

Consequently the primitive third pair is the pair of absolute homogeneous values $N_h=a(a^8-6a^4b^4-3b^8)$, $G_h=b(3a^8+6a^4b^4-b^8)$, divided by their common divisor and ordered. For coprime odd $a,b$ their gcd is exactly $8$. The two homogeneous values each have valuation three at 2. At any odd common prime both coordinates would be units. Putting $u=(a/b)^4$ gives $f=u^2-6u-3=g=3u^2+6u-1=0$. But $g-3f=8(3u+1)$ precludes the prime 3, and $3u=-1$ gives $9f=-8$. The two homogeneous forms have no common nonzero real zero either. On normalizing $\max(|a|,|b|)=1$, continuity and compactness give $r_3\asymp\max(|a|,|b|)^9$ with absolute constants.

Set $H=N+G=(t-1)B(t)$ where

$$ B=t^8+4t^7+4t^6+4t^5-2t^4+4t^3+4t^2+4t+1. $$

The exact remainder of $B$ modulo $t^4+1$ is $4$. Indeed $B=(t^4+4t^3+4t^2+4t-3)(t^4+1)+4$, giving resultant $256$. For the homogeneous octic $B_h(a,b)=b^8B(a/b)$ and any coprime odd $a,b$, the remainder is $4b^8$. Since $\gcd(b,a^4+b^4)=1$ and $a^4+b^4\equiv2\bmod16$, one gets $\gcd(B_h(a,b),a^4+b^4)=2$. In particular the index-three depth condition at 11 and a quartic-square condition at a different eligible prime can be imposed simultaneously by the Chinese remainder theorem. The height of the resulting solution is a further constraint. [Lean gcd theorem](../lean/FirstLinearHensel.lean) · [Symbolic identity and resultant check](../scripts/prescribed_first_hits.gp)

At $t=2\bmod11$, $N=6$, $G=5$ modulo 11, and $t^4+1=6\bmod11$. Neither $t$ nor $t\pm1$ vanishes. The integer values $H(2)=1177$ and $H'(2)=5085\equiv3\bmod11$ give a simple root. Lift this root for $H(t)-11^e$ modulo $11^{e+1}$ and impose $r\equiv1\pmod6$. The least positive simultaneous solution satisfies $1<r\le6\cdot11^{e+1}$. In fact $r\ge13$, so $N(r),G(r)>0$. The sum $r_3+s_3=(N(r)+G(r))/8$ survives any exchange of coordinates, and the difference and the two coordinates are 11-adic units. This proves the claimed exact depth and the $1/9$ bound. Examples of the prescribed congruence at $e=1,2,3$ give $r=541,5821,55915$. The smaller seed $r=13$ already has depth three, with a different nonzero leading digit. [Lean proof for every depth](../lean/FirstLinearHensel.lean) · [Tripling and valuation checks](../scripts/first_linear_primes.gp)

## Sharp height exponent on the same local branch

An elementary determinant argument strengthens $1/9$ to $2/9$ along infinitely many depths when both coordinates may vary. Let $\beta\in\mathbf Z_{11}$ be the root of $B$ congruent to 2. It is irrational since $B$ is monic with constant term one and $B(1)=24$, $B(-1)=-8$. In this residue disk, $v_{11}(H(t))=v_{11}(t-\beta)$ by the unit derivative. Define $\Lambda_e=\{(a,b):a-\beta b\in11^e\mathbf Z_{11}\}$, of index $11^e$ in $\mathbf Z^2$. Infinitely many $e$ have shortest Euclidean vector length $\lambda_e\ge\tfrac12 11^{e/2}$. Otherwise the shortest vectors at successive large levels would have determinant bounded by $(\sqrt{11}/4)11^e<11^e$. Their determinant is a multiple of $11^e$, so all these vectors would lie on a single rational line. On a fixed primitive line $(u,v)$ every multiple that belongs to $\Lambda_e$ has coefficient divisible by $11^{e-v_{11}(u-\beta v)}$ for large $e$, contradicting the assumed short lengths.

At such a level a shortest lattice vector has length $O(11^{e/2})$ by Minkowski, and a shortest reduced transverse basis vector has perpendicular component $11^e/\lambda_e$ and parallel component at most $\lambda_e/2$. Both basis vectors therefore have lengths $O(11^{e/2})$. Choose a translate $(r,1)+66\Lambda_e$ with the integer seed above. All its points satisfy the same conditions modulo $6$ and give a unit denominator with $v_{11}(a-\beta b)=e$. Its covering radius is $O(11^{e/2})$. Hence the translate contains a point with $2b<a<3b$ and $0<b<a\ll11^{e/2}$ by choosing the center of a disk of that covering radius lying in this cone at distance $O(11^{e/2})$ from the origin. Divide both coordinates by their gcd, prime to 66. This preserves the local depth, the cone and admissibility. Both tripling forms are positive in this cone, so the first linear hit again occurs on their sum. Thus $11^{e-1}\gg r_3^{2/9}$ on this sequence.

Conversely, for all primitive seeds on this disk the $11$-adic Roth theorem gives $11^e\ll_\eta\max(a,b)^{2+\eta}$ for every $\eta>0$. Together with the height comparison this proves sharpness of the lower exponent on this fixed branch. [Ridout's theorem on approximation of a $p$-adic algebraic irrational, Theorem 1.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/58DEBA6DAE9C68C5DFC7C0E6F80F4CC8/S0004972718000515a.pdf/on-mahlers-classification-of-p-adic-numbers.pdf#page=3)

## Which primes can be prescribed?


Write $f=t^8-6t^4-3$. The four marked polynomials on the third slope are

$$N=t f(t),\quad G=-t^8 f(1/t),\quad N+G=(t-1)B(t),\quad N-G=(t+1)B(-t).$$

For $q>3$, every nonzero root of these octics yields a fresh good prime for an admissible seed and no other residue can yield such a prime. Indeed the four original marks are $0,\infty,\pm1$, none a root of these homogeneous octics modulo $q$. At $t^4=-1$ one has $N=4t$ and $G=-4$, so the quartic shares no such root. Inversion and negation preserve this exclusion. The octic absolute discriminants are $2^{32}3^7$ for $f$ and $2^{30}3^7$ for $B$. Each root is simple and the odd gcd argument prevents cancellation in the primitive third pair. Thus any desired positive depth occurs after lifting at that prime and imposing $r\equiv1\pmod6$. Taking a sufficiently large positive integer representative ensures $N(r),G(r)>0$ for the sum/difference coordinates. Reordering the primitive pair preserves the divisibility of either signed half-mark, and interchanges only the names of the numerator and denominator marks.

The joint splitting field of $f,B$ has degree 32. The exact action on their two sets of eight roots gives the following table.

| Fixed $f$-roots | Fixed $B$-roots | Number of automorphisms |
|---:|---:|---:|
| 0 | 0 | 21 |
| 0 | 8 | 1 |
| 2 | 2 | 8 |
| 8 | 0 | 1 |
| 8 | 8 | 1 |

Chebotarev gives natural density $11/32$ among all primes for at least one of the four marks, and $5/16$ for the sum mark. The checker verifies that $B$ is irreducible modulo 5 and that its factor degrees over a root field and its compositum with $\mathbf Q(i)$ are $1,1,2,2,2$ and eight ones, respectively. It constructs both degree-16 splitting fields and the joint field. Each of the 32 distinct images of its primitive element is an exact root of its defining polynomial and permutes both lists of roots. [Exact PARI/GP certificate](../scripts/first_linear_primes.gp) · [H. Lenstra, Fact 2.1 and Theorem 3.1](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf#page=3)

## Four distinct large primes on every unbounded sequence of seeds

Fix a cutoff $T\ge3$. For all but finitely many admissible primitive seeds $(a,b)$, **each** of the four marks at index three has a prime $q>T$ that occurs there to odd valuation and was absent at index one. The four primes are distinct and split in $\mathbf Q(\sqrt3)$.

To see this, take the four homogeneous octics attached to $f(t)$, $t^8f(1/t)$, $B(t)$ and $B(-t)$ above. For any one of them, write $P_h(a,b)=c m^2$ with $c$ a signed squarefree integer. If every prime of odd valuation is at most $T$, only finitely many $c$ occur. For each such $c$, the rational slope $t=a/b$ gives a point $(t,m/b^4)$ on $c y^2=P(t)$. Each octic is separable of degree eight, so its double cover of the projective line has eight simple branch points and genus three. Faltings's theorem gives only finitely many slopes for each $c$. The finite union over all four octics proves the simultaneous assertion about their values. [Faltings's theorem, Poonen, slide 11](https://math.mit.edu/~poonen/slides/rational.pdf#page=11)

For $q>3$ the original marks are units at any root of these octics, and the four new marks have disjoint support at $q$ by the tripling identities above. The linear prefactor and normalization by 8 preserve the valuation. For splitting, $f(t)=(t^4-3)^2-12$. With $u=ab$ and $F=a^4+b^4$, the other identity is

$$B_h(a,b)=\bigl(F+2u(a^2+b^2)\bigr)^2-12u^4.$$

Every relevant $q$ is prime to $ab$, so the corresponding identity makes $3$ a nonzero square modulo $q$. For example, on $(a,b)=(145,67)$ one can take $17592957279402119$, $4082582456101$, $2136188473$ and $13221146623469053$ on the four octics in the displayed order. This argument gives no rate in terms of seed height and allows odd valuations larger than one. [Exact octic identities and prime certificates](../scripts/prescribed_first_hits.gp)

## Prescribing an entire list on the same sum

Take any finite nonempty set $S$ of the eligible sum-mark primes, all greater than 3. For each prescribe an integer $e_q\ge1$. Write $k=|S|$, $R=\prod_{q\in S}q$ and $m=\prod_{q\in S}q^{e_q}$. There is an admissible seed $(r,1)$ for which all these primes first appear at index three, each with valuation exactly $e_q$ on the sum. One can take

$$r\le 6m\left\lceil2(5/2)^k\right\rceil.$$

Lift one simple root in each field to a root of $H$ modulo $q^{e_q}$. The Chinese remainder theorem with $r\equiv1\bmod6$ gives a representative $0<r_0\le6m$. In $r=r_0+6mj$, there is precisely one forbidden residue of $j\bmod q$ for each $q$. Taylor expansion at $r_0$, divided by $q^{e_q}$, has nonzero linear coefficient modulo $q$, and the forbidden value gives an unwanted extra factor of $q$. In any interval of $T$ consecutive $j$, inclusion–exclusion counts $T\prod_{q\in S}(1-1/q)$ allowed choices with absolute error at most $2^k$. Each factor in the product is at least $4/5$. The stated ceiling therefore suffices starting at $j=0$. Since $B(1)=24$, the resulting positive $r\equiv1\bmod6$ is at least 7, where both signed triple coordinates are positive.

In particular, take **exactly two** at every prime, so that $m=R^2$. The product $R$ divides $A_0(3)/\operatorname{rad}(A_0(3))$. Uniformly over these moving lists,

$$R\gg_\eta r_3^{\,1/18-\eta}\qquad(\eta>0).$$

Indeed $(5/2)^k\ll_\delta R^\delta$ for every $\delta>0$ because the primes are distinct. The degree-nine height comparison gives $r_3\ll_\delta R^{18+9\delta}$. Thus even a power of the height in freely chosen first repeats can be realized on one linear factor. The kernel varies in this construction. The replay verifies 544 prescribed valuations, including 32 simultaneous exact squares on a pair of height 1,328 decimal digits. [Moving-list replay](../scripts/prescribed_first_hits.gp)

## What the squarefree kernel must contribute

For a primitive input $(a,b)$ of height $H_0=\max(a,b)$ write $a^4+b^4=D h_1^2$. The third pair has the same $D$ and height $r_3\asymp H_0^9$. Put $W_3=\operatorname{rad}(r_3s_3(r_3-s_3)(r_3+s_3))\sqrt D$. If $11^e$ divides the sum at the new pair, then its linear product divided by its radical is at least $11^{e-1}$. Also $\sqrt D\le\sqrt2 H_0^2/h_1$. Consequently

$$\frac{W_3}{r_3^4}\ \le\ \frac{\sqrt2\, H_0^2}{11^{e-1} h_1}.$$

On the infinitely many pairs above with $11^e\gg H_0^2$, this yields $W_3\ll r_3^4/h_1$. If $h_1\ge H_0^\delta$ for any fixed $\delta>0$ along an unbounded subsequence of those pairs, the third pairs violate the integer abc finiteness criterion, for instance at loss $\delta/18$. Proving $h_1=H_0^{o(1)}$ on this branch is therefore necessary for integer abc. [Note 00](00-effective-abc.md) supplies the required finiteness and hence the estimate. [Integer abc and the exact exceptional-set quantifiers](15-integer-abc-and-finite-exceptions.md)

The near-optimal candidates admit a short enumeration by height. For any fixed $c>0$, there are $O_c(\log(2X))$ such positive primitive pairs with $2<a/b<3$, $H_0\le X$ and $11^e\ge cH_0^2$. At each exact depth $e$, the determinant of two distinct pairs is a nonzero multiple of $11^e$. Their slopes are separated by at least $11^e/(bb')\ge c$ in an interval of length one. There are $O_c(1)$ candidates at that depth. The nonzero homogeneous octic $b^8B(a/b)$ has absolute value $O(X^8)$ and valuation $e$, so only $O(\log(2X))$ depths occur. This count includes all possibilities for the prime factors of $h_1$.

One candidate actually crosses a finite-exception threshold. At $(a,b)=(3676451,1782329)$ we have $47\cdot11^{11}<a^2<48\cdot11^{11}$ and

$$ a^4+b^4=2\cdot73^2\cdot337537\cdot53588100794963017. $$

Here $h_1=73$. The third pair has 59-digit height and $A_0(3)/\operatorname{rad}(A_0(3))=3^2\,11^{10}$. Writing $J_3=\operatorname{rad}(A_0(3))$, the integer comparisons $(J_3^2D)^{51}<r_3^{406}$ and $(J_3^2D)^{50}\ge r_3^{398}$ locate its loss between $1/51$ and $1/50$. An individual exceptional pair is compatible with the finiteness conjecture. [Exact coordinates, factorization and exponent comparisons](../scripts/prescribed_first_hits.gp)

In the balanced window $11^e/256\le a^2\le256\cdot11^e$, $2b<a<3b$, $\gcd(ab,66)=1$, lattice enumeration through exact depth $1\le e\le32$ gives 60 primitive pairs. The quartics have up to 72 digits. Complete prime factorization gives $h_1>1$ on precisely two rows, $(a,b)=(145,67)$ with $h_1=17$ and the row above with $h_1=73$. The replay reconstructs each quartic and checks the primality of all 254 prime-factor entries. [Enumeration and independent certificates](../scripts/prescribed_first_hits.gp)

Every **fixed finite set** of primes accounts for only $H_0^{o(1)}$ of $h_1$ on this branch. To see it, the prime 2 never divides $h_1$, and 11 is a unit of $a^4+b^4$ in the chosen residue disk. Each other divisor $p$ of $h_1$ is odd, $b$ is a $p$-adic unit, and the factorization of $t^4+1$ at its simple roots gives a root $\zeta_p$ with $v_p(a-\zeta_p b)=v_p(a^4+b^4)\ge2v_p(h_1)$. At 11 take the forms $X-\beta Y,Y$. At each selected $p$ take $X-\zeta_pY,Y$, and at infinity take $X,Y$. For a fixed finite set $S$, the subsets and root choices form a finite list. Each product of absolute values is at most

$$H_0^2\ 11^{-e}\prod_{p\in S}p^{-2v_p(h_1)}.$$

If the part of $h_1$ supported on $S$ exceeded $H_0^\delta$ on the displayed sequence, the product would be $\ll H_0^{-2\delta}$. The $p$-adic Subspace Theorem puts all sufficiently large such points in finitely many rational lines. A positive primitive pair is unique on its line. This proves the fixed-set assertion for every $\delta>0$. The remaining square divisors can change their prime support with the height. [Schlickewei's theorem, Evertse's formulation, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1)

## Every point in the searched endpoint window is primitive

Let $(a,b)$ be an admissible seed on the specified $11$-adic branch, $2b<a<3b$, and put $a^4+b^4=Dh^2$, $e=v_{11}(B_h(a,b))$. Suppose $11^e\ge ca^2$, with $c>0$. If the corresponding point $P$ on $E_D:y^2=x^3+D^2x$ is a nontrivial integer multiple modulo rational torsion, then

$$ a<16^{17/123}c^{-25/41}. \tag{3} $$

At $c=1/256$ **every such point is primitive in $E_D(\mathbf Q)/E_D(\mathbf Q)_{\rm tors}$**, at every rank and depth. In particular this covers both square-part hits and every row of the complete census above. Here primitive means that $P=mQ+T$ with $Q$ rational and $T$ rational torsion forces $|m|=1$.

A kernel $D$ of Mordell–Weil rank one therefore supplies **at most one** such row. More generally, two distinct rows for the same $D$ give linearly independent points modulo torsion. Indeed dependent primitive vectors in a free abelian group agree up to sign. Negation preserves the abscissa, while translation by the rational point of order two replaces $x/D$ by its reciprocal. Only one of the corresponding positive slopes can lie in $(2,3)$, and its coprime numerator and denominator determine the row.

The reduced doubled abscissa of the seed has denominator $(abh)^2>1$, so $P$ has infinite order. Also $D>2$. Indeed $E_2$ is isogenous to the congruent-number curve $y^2=x^3-x$, which has rank zero by Fermat's right-triangle theorem. Since $3\nmid D$, reduction at 3 embeds rational torsion into a group of order four. Its reduction kernel is torsion-free by the formal logarithm on $3\mathbf Z_3$. The only rational point of order two is $T_0=(0,0)$. A rational half would have $x=D$ and $y^2=2D^3$, impossible for squarefree even $D>2$. Thus the rational torsion consists of $O,T_0$. [Doubled abscissa](20-counting-moving-primes.md) · [Two-isogeny](08-round135-improvements-and-qcurve.md) · [Congruent number one, §6.5](https://wstein.org/edu/2007/spring/ent/ent-html/node92.html) · [Formal logarithm, IV.6.4](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=150)

The curve has good reduction at 11 since $(a/b)^4+1\equiv6\bmod11$. There are twelve points over $\mathbf F_{11}$, by cancellation of the quadratic-character sum at $x$ and $-x$. The unique involution makes this group cyclic. Modulo 11 one has $x(P)/D=4$ and $x(3P)/D=1$ by the tripling formula. Thus $3P$ reduces to an order-four point, and $P$ reduces to a generator since an order-four point would itself have abscissa $D$. Adding $T_0$ to a generator preserves order twelve. Consequently $P=mQ+T$ implies $\gcd(m,12)=1$ and $Q$ also has order twelve on reduction. Take $m>0$ by changing the sign of $Q$. A nontrivial multiple has $m\ge5$.

The abscissa squareclass homomorphism sends $P$ to $[D]$, $T_0$ to $[D^2]=1$ and $O$ to 1. Since $m$ is odd, $x(Q)/D$ is a rational square. Writing its positive square root in lowest terms recovers a primitive quartic seed for $Q$ by the curve equation and squarefreeness of $D$. Both coordinates are odd and prime to 3, since $D$ is even and $D\equiv2\bmod3$. They are unequal because equality would give torsion. Their maximum is at least 5. The same square chart applies to $3Q$. Write $x(3Q)/D=(r/s)^2$ with $r,s>0$ coprime. [Abscissa homomorphism, Lemma 25.4](https://math.mit.edu/classes/18.782/2023sp/LectureNotes25.pdf#page=5)

Both $3P$ and $3Q$ reduce to points of order four. Each such reduction lifts at 11 to an order-four point of abscissa exactly $D$, by Hensel's lemma on its unit ordinate. For $R=P,Q$ put $e_R=v_{11}(x(3R)/D-1)$. The function $x/D-1$ is a local parameter at that lift with unit differential relative to the invariant differential. Translation to the origin and multiplication by four preserve this depth. Thus $e_R$ is the valuation of the formal logarithm of $12R$. Since $12P=m(12Q)$, $e_P=e_Q+v_{11}(m)$. At $P$ the factors $N-G$, $G$, $t-1$ are units at $t=a/b\equiv2\bmod11$; hence $e_P=e$. At $Q$, the two coordinates $r,s$ above are units, and exactly one of $(r+s)/2,(r-s)/2$ is divisible by $11^{e_Q}$. Its absolute value is strictly less than $H_3=\max(r,s)$. [Local parameter and lifting law](24-first-linear-primes.md) · [Formal group at good reduction, VII.2.2](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=204)

Set $\Delta=(\log16)/6$. For a seed of height $H$ and point $R$, the uniform duplication estimate gives $|\log H-\widehat h(R)|\le\Delta$. In particular $\widehat h(Q)\ge\log5-\Delta>1$ and

$$e\log11<9\widehat h(Q)+\Delta+v_{11}(m)\log11,\qquad
m^2\widehat h(Q)=\widehat h(P)\le\log a+\Delta.$$

If $11\nmid m$ the last local cost is zero. Otherwise $m\ge11$ and $v_{11}(m)\log11\le\log m\le m\le(9/25)(m^2-25)\widehat h(Q)$. These inequalities give $25e\log11<9\log a+34\Delta$. Combining with $ca^2\le11^e$ gives (3). For $c=1/256$ this forces $a<44$ since $2^{668}<44^{123}$. On the other hand $\log a\ge25(\log5-\Delta)-\Delta>\log44$ since $44^6\,16^{26}<5^{150}$. This proves primitivity in the whole stated window. [Uniform height comparison](23-first-primes-on-odd-multiples.md) · [Lean scalar inequality and integer cutoffs](../lean/FirstLinearHensel.lean) · [Reduction and local-depth checks](../scripts/prescribed_first_hits.gp)

## Two primitive rows on the same squarefree kernel

Take two distinct rows of the branch above with the same $D$, heights $a_1\le a_2$, and $11^{e_i}\ge c a_i^2$ for a fixed $c>0$. Assume both points are primitive modulo rational torsion, which the preceding theorem guarantees for $c=1/256$ or for sufficiently large $a_1$ at any fixed $c$. They span a rank-two subgroup of the free Mordell–Weil lattice. Write $I$ for its index in the intersection of its rational span with that lattice. For every $0<\eta<1/2$, if $a_1$ is sufficiently large in terms of $c,\eta$ and $a_2\le a_1^{3/2-\eta}$, then **$I=1$**, uniformly in $D$. At rank two these points give a basis modulo torsion.

Here are the individual index estimates, with $k=\min(e_1,e_2)$, $q_i=\widehat h(P_i)$ and $\Delta=(\log16)/6$ as above:

$$
 2\mid I\quad\Longrightarrow\quad
 a_2\ge\frac{c^{5/4}a_1^{3/2}}{16\,10^{1/4}},\qquad
 p\mid I,\ p\text{ odd prime}\quad\Longrightarrow\quad
 p\big((k-v_{11}(p))\log11-\Delta\big)\le2\sqrt3\sqrt{q_1q_2}.
$$

Every reduction at 11 has a unique lift of order dividing 12, since multiplication by 12 is an automorphism on the formal kernel. For a rational point $R$ let $w(R)$ be the valuation of its formal logarithm after subtracting that lift, with value $+\infty$ at torsion. This agrees with $v_{11}(\log(12R))$. Choose the signs of $P_1,P_2$ so that both reduce to the same generator, whose lift is $T$. This is possible since the scaled abscissas are both $4\bmod11$. Then $w(P_i)=e_i$ and every integer combination has depth at least $k$. Rational torsion translates preserve depth and height.

Three local height estimates will be used. If the lift is $O$ or the rational torsion point $T_0$, translate to the origin. There the abscissa has valuation $-2w$, giving $\widehat h(R)\ge w\log11-\Delta$. If the lift has order four, write $z=x(R)/D=A/B$ in positive lowest terms. Then $11^w\mid A-B$ with $A\ne B$, so $\widehat h(R)\ge w\log(11)/2-\Delta$. When $z$ is also a rational square the half-sum or half-difference argument above strengthens this to $w\log11-\Delta$. Finally, if the lift has order three or six, translate by $T_0$ when necessary to reach order three. Its abscissa satisfies $3z^4+6z^2-1=0$ by the 3-division polynomial. At a nontorsion rational point in that residue disk the corresponding integer $3A^4+6A^2B^2-B^4$ is nonzero, divisible by $11^w$, and at most $10\max(A,B)^4$ in absolute value. Thus $\widehat h(R)\ge(w\log11-\log10)/8-\Delta$. All these estimates use $|\widehat h(R)-h(z)/2|\le\Delta$. [Uniform abscissa-height estimate](23-first-primes-on-odd-multiples.md) · [Local division and test points](../scripts/prescribed_first_hits.gp)

If $2\mid I$, the two primitive generators represent the same nonzero class modulo 2. Hence $P_1-P_2=2Q+T'$ for $T'=O$ or $T_0$ and $w(Q)\ge k$. If $T'=O$, the lift of $Q$ is $O$ or $T_0$ and $\widehat h(P_1-P_2)\ge4k\log11-4\Delta$. If $T'=T_0$, the lift of $Q$ is $3T$ or $9T$, so $\widehat h(P_1-P_2)\ge2k\log11-4\Delta$. Now $W=P_1-Q$ has lift $-2T$ or $-8T$, of order six or three. It has depth at least $k$ and $2W=P_1+P_2+T'$. This gives $\widehat h(P_1+P_2)\ge(k\log11-\log10)/2-4\Delta$. The parallelogram identity in both cases yields $q_1+q_2\ge(5/4)k\log11-(\log10)/4-4\Delta$. Substitute $q_i\le\log a_i+\Delta$ and $k\log11\ge2\log a_1+\log c$ to obtain the even-index estimate. [Lean scalar height comparison](../lean/FirstLinearHensel.lean)

For an odd prime $p\mid I$, enlarge the generated lattice $L$ to an intermediate lattice $M$ with $[M:L]=p$. All classes of $M$ have depth at least $k-v_{11}(p)$. Let $j$ be the reduction coefficient relative to $T$ taken modulo 6, accounting for $T_0=6T$ on reduction. The abscissa squareclass on $L$ is $[D]^{j\bmod2}$, so the same holds on $M$ by applying it to $pR$. In the index-three sublattice $M_0$ with $j=0\pmod3$, lifts either are rational torsion or have order four with abscissa squareclass $[D]$. Thus every nonzero vector has squared height norm at least $(k-v_{11}(p))\log11-\Delta$. The covolume of $M_0$ for this norm is at most $3\sqrt{q_1q_2}/p$. The shortest squared norm of a plane lattice is at most $2/\sqrt3$ times its covolume, by a reduced basis. This proves the odd-index estimate. Since $p\ge3$ and $v_{11}(p)\le1$, an odd index divisor along a sequence with $a_1\to\infty$ forces $\liminf \log a_2/\log a_1\ge3$. The two estimates together prove the saturation assertion.

In particular there are at most $2^{\operatorname{rank}(E_D)-1}$ rows of a fixed represented kernel in $[X,X^{3/2-\eta}]$ for all sufficiently large $X$ in terms of $c,\eta$. Distinct rows there have distinct classes modulo 2, all lying in the fiber $j\equiv1\pmod2$. On $E_{626}$ the arithmetic control uses two independent rows of 63 and 61 decimal digits at depth one, outside the $c=1/256$ window, to test the local calculations on an actual rational half. For an isolated rank-one row, primitivity instead identifies its height with the regulator, giving $\log h=2\operatorname{Reg}(E_D)-\tfrac12\log D+O(1)$. The needed $h=a^{o(1)}$ on these rank-one rows is equivalent to $\operatorname{Reg}(E_D)=(1/4+o(1))\log D$ along unbounded sequences. A corresponding upper bound for those regulators remains open.

## Detecting rational classes modulo 2 at small primes

Let $D=2d$ be the squarefree kernel of a primitive odd quartic $a^4+b^4$. At most $\operatorname{rank}(E_D)+1$ good primes $q\ll\log^2(2D)$ suffice to make the reduction map

$$E_D(\mathbf Q)/2E_D(\mathbf Q)\longrightarrow\prod_q E_D(\mathbf F_q)/2E_D(\mathbf F_q)$$

injective. Each prime may be taken $1\bmod8$, with the single allowed exception $q=5$. The prime bound uses Dirichlet GRH. Every odd $p\mid d$ is $1\bmod8$ since $a/b$ has order eight modulo $p$, so 5 is always a prime of good reduction. [Dirichlet GRH verification](https://math.mit.edu/~drew/shortgrh/) · [Lamzouri–Li–Soundararajan, Theorem 1.4](https://arxiv.org/pdf/1309.3595#page=3)

Write $\phi:E_D\to E'$ for the rational 2-isogeny with kernel generated by $(0,0)$ and $\hat\phi$ for its dual. The first isogeny descent takes $P$ to the rational squareclass $\alpha=x(P)$, with values 1 at the origin and $D^2$ at $(0,0)$. Its kernel is $\hat\phi E'(\mathbf Q)$. Each $\alpha$ is positive and has a squarefree representative dividing $2d$. If $\alpha=2$, the nonsquare $(2/5)=-1$ detects $P$ by reduction at 5. If $\alpha$ has an odd prime factor, its quadratic character is independent of the two characters defining $q\equiv1\pmod8$. Thus one can prescribe $(\alpha/q)=-1$ there. The isogeny descent commutes with reduction at the selected good odd primes. [Silverman, *The Arithmetic of Elliptic Curves*, Proposition X.4.9](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=350)

If $\alpha=1$, choose $R\in E'(\mathbf Q)$ with $\hat\phi R=P$. Scale the model $y^2=x^3-4D^2x$ of $E'$ by $(x,y)=(4X,8Y)$ to obtain $Y^2=X^3-d^2X$. Its descent class $\gamma(R)$ is represented by a signed divisor of the odd integer $d$. Indeed at any prime $p\nmid d$, negative valuation of $X$ is even by the cubic term, and positive valuation is even because $X^2-d^2$ is a unit. The special values at the origin and $(0,0)$ are $1,-d^2$. The two lifts of $P$ differ by the kernel of $\hat\phi$, so their classes differ by $-1$. Since $[2]=\hat\phi\phi$, the class of $P$ modulo 2 is zero exactly when $\gamma(R)\in\{1,-1\}$ modulo squares. Otherwise prescribe $(\gamma(R)/q)=-1$ at $q\equiv1\pmod8$. Both lifts then give a nonsquare in $\mathbf F_q$ and the reduction of $P$ is nonzero modulo 2. [Two-isogeny descent and its squareclasses, §2](https://alozano.clas.uconn.edu/wp-content/uploads/sites/490/2014/01/ALP-2-23-07.pdf#page=3)

If the class 2 occurs in the first descent, start with 5. On each remaining nonzero kernel of the reductions already chosen, select one nonzero class and perform the appropriate test above. The coset modulo $8d$ has index at most eight, so each new prime is $O(\log^2(2D))$. Each step lowers the dimension of the kernel. Its starting dimension is $\operatorname{rank}(E_D)+1$ because $(0,0)$ is the only nonidentity rational point of order two. This proves the bound, including the step at 5 when used.

For $D=626$, the rational point with abscissa $2(18809/1129)^2$ gives the exceptional first class. At the two primes $5009$ and $120193$, both $1\bmod(8D)$, its reduction has a half only at $120193$. With $i^2=-1$ the other two local coordinates $x\pm626i$ are nonsquares at $5009$ and squares at $120193$. All rational Dirichlet characters modulo $8D$ agree there. The pair $17,41$ nevertheless detects all three independent classes on this particular curve. The computation distinguishes a claim about a fixed residue class from the existence of a short list of detecting primes. The reduction map gives no height estimate for an isolated class. [Bekker–Zarhin, Theorem 2.1](https://arxiv.org/pdf/1702.02255#page=2) · [Direct doubling checks](../scripts/prescribed_first_hits.gp)

There is a qualitative version using only primes $1\bmod8$. Put $k=\mathbf Q(i)$ and $K=k(\sqrt2)$. We claim $E_D(\mathbf Q)\cap2E_D(K)=2E_D(\mathbf Q)$. If $P=(x,y)$ with $y\ne0$ has a half in $K$, the split cubic criterion gives $x+iD$ a square in $K$. Write $x+iD=\epsilon(u+iv)^2$ with $u,v\in\mathbf Q$ and $\epsilon\in\{1,2\}$, by squaring an element of $k+k\sqrt2$ and comparing coefficients. Taking the Gaussian norm shows $x^2+D^2$ is a rational square. Hence $x$ is a rational square by the curve equation. For $\epsilon=2$ we would have $D=4uv$ and $x=2(u^2-v^2)$. Since $v_2(D)=1$, the valuations of $u$ and $v$ sum to $-1$ and are unequal. It follows that $v_2(x)$ is odd, contradicting squareness. Thus the two conjugate radicands already have conjugate square roots in $k$. Choose the sign of the rational square root of $x$ to make the product of the three roots $-y$. The halving formulas, symmetric in these roots, then give a rational half. The torsion point $(0,0)$ has halves with abscissas $\pm D$ and ordinates requiring $\sqrt d$ in $K$. A positive odd squarefree $d$ is a square in $K$ only for $d=1$, in which case $(2,4)$ is a rational half. [Halving formulas and descent, Bekker–Zarhin, Theorems 2.1 and 4.1](https://arxiv.org/pdf/1702.02255) · [Lean proof of the dyadic obstruction](../lean/FirstLinearHensel.lean)

For each rational class with no half in $K$, the Galois group over $K$ of the field of its halves acts by translations since $E_D[2]\subset E_D(K)$. Some translation is nonzero and fixes no half. Chebotarev gives primes with this Frobenius conjugacy class over $\mathbf Q$. They split in $K$, and away from the finite set of bad primes the reduction of the point has no half there. Repeating on the remaining kernel gives injectivity with at most $\operatorname{rank}(E_D)+1$ primes all $1\bmod8$. This argument supplies no squared-logarithm bound for the class $\alpha=2$ when 5 is excluded. [Chebotarev, Lenstra, Theorem 3.1](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf#page=3)

## A height gap for moving primes that occur on several rows

Take distinct primitive inputs $(a_i,b_i)$ in $2<a_i/b_i<3$, ordered by $a_1\le\cdots\le a_k$. Assume $11^{e_i}\ge c a_i^2$ for the common constant $c>0$, with $e_i=v_{11}(a_i-\beta b_i)$ as above. Write $a_i^4+b_i^4=D_i h_i^2$. Both the kernels and the prime factors of $h_i$ can vary freely.

For $i<j$, let $g_{ij}$ be the product of $p^{\min(v_p(h_i),v_p(h_j))}$ over primes common to $h_i,h_j$ at which $a_i/b_i$ and $a_j/b_j$ have the same residue modulo $p$. Then

$$ 12c\,g_{ij}^{\,2}<\frac{a_j}{a_i}. \tag{2} $$

Indeed every such $p$ is odd, different from 11, and has four simple quartic roots. Equality of the two residues modulo $p$ forces equality modulo $p^{2\min(v_p(h_i),v_p(h_j))}$ by unique lifting. Both inputs approximate the same $\beta$ at 11, and all four coordinates are odd. Thus $2\cdot11^{\min(e_i,e_j)}g_{ij}^2$ divides the nonzero determinant $a_i b_j-a_j b_i$. The two reciprocal slopes are in $(1/3,1/2)$, so the determinant has absolute value strictly below $a_i a_j/6$. Since $11^{\min(e_i,e_j)}\ge c a_i^2$, (2) follows. Lean checks the coprime-modulus combination and the underlying height gap for $0<b_i<a_i$. The factor 12 comes from parity and the narrower real interval. [Lean companion](../lean/FirstLinearHensel.lean)

One can discard the assumption that the residues match in advance. For each prime power set $T_{p,v}=\#\{i:p^v\mid h_i\}$. Define $C(4t+r)=4\binom t2+rt$ for $0\le r<4$. Then

$$
2\sum_{p,v\ge1} C(T_{p,v})\log p
 \ \le\ \sum_{i<j}\log\frac{a_j}{12c\,a_i}.
$$

For a fixed $p,v$ distribute the $T_{p,v}$ hits into the four residue classes of quartic roots. The number of pairs with equal residues is smallest when their occupancies differ by at most one, giving $C(T_{p,v})$. Sum this inequality over prime powers and apply (2) to each pair. The bound is uniform in the identities, sizes and number of the primes.

In particular, on five rows any positive common divisor $m\mid\gcd(h_1,\dots,h_5)$ satisfies

$$
 (12c)^{10}m^2<\prod_{i<j}\frac{a_j}{a_i}
 =\left(\frac{a_5}{a_1}\right)^4\left(\frac{a_4}{a_2}\right)^2
 \le\left(\frac{a_5}{a_1}\right)^6 .
$$

When $m$ is a prime power, two of the five rows have the same root for that prime and (2) gives $a_5/a_1>12c\,m^2$. The composite bound also covers the case where different primes match on different pairs. Primes occurring on at most four rows each have $C(T_{p,v})=0$ at every layer. Controlling square powers confined to such rows remains part of the abc question.

For example $(145,67)$ at depth two and $(116209836043927726751921,40437106419778668302123)$ at depth 43 have slopes equal to $110\bmod17^2$. Each square factor has exact 17-adic valuation one. The absolute determinant equals $11^2\,17^2\cdot54982372503510274488$, with final factor prime to 11 and 17. [Five-row arithmetic check](../scripts/prescribed_first_hits.gp)

## Prescribing a fresh quartic square prime below the endpoint

The constant-factor condition $11^e\ge c a^2$ is consequential. **For every fixed $0<\delta<2$**, there are infinitely many primitive admissible inputs in the same real cone and the same $11$-adic branch with

$$
 11^{e_j}\ge a_j^{\,2-\delta},\qquad
 11^{e_j}=a_j^{\,2-\delta+o(1)},\qquad
 p_j^{v_{p_j}(h_j)}=a_j^{\,\delta/2+o(1)} .
$$

The $p_j$ can be chosen from any infinite subset of primes $1\bmod8$. The **entire square parts** $h_j$ can be chosen pairwise coprime. Thus a fixed positive exponent loss in the depth assumption admits genuinely new square factors of power size.

To prove this, fix one such $p$ and a fourth root $\zeta$ of $-1$ in $\mathbf Z_p$. For fixed positive integers $k,\ell$, set $Q=11^k p^{2\ell}$. The simultaneous lattice

$$
 a-\beta b\in11^{nk}\mathbf Z_{11},\qquad
 a-\zeta b\in p^{2n\ell}\mathbf Z_p
$$

has index $Q^n$ by the Chinese remainder theorem. At infinitely many $n$ its shortest vector has length $\gg_Q Q^{n/2}$. Indeed if all successive shortest lengths eventually lay below $c_Q Q^{n/2}$ with $c_Q^2\sqrt Q<1$, their successive determinants would have to vanish. On any primitive rational line both local differences have finite valuation, because both $\beta$ and $\zeta$ are irrational. A nonzero multiple on that line would therefore require a coefficient $\gg_{\mathrm{line}} Q^n$, a contradiction.

At those levels a reduced basis has lengths $O_Q(Q^{n/2})$, as in the one-place argument above. Choose a coset of $66p$ times the lattice in which $(a,b)\equiv(1,1)\bmod6$, the two denominators are units, and the valuations are **exactly** $nk$ and $2n\ell$. For example take $b=1$ initially, choose one nonzero next digit relative to each local root by the Chinese remainder theorem, then translate. One may also require $a\equiv b\equiv1$ at any fixed finite list of other odd primes by multiplying the translating lattice modulus by their product. A point in this coset and $2b<a<3b$ has positive height $a=O(Q^{n/2})$ with a constant depending on the fixed local data. Divide the coordinates by their common divisor. The resulting primitive pair retains both exact depths, still belongs to the original lattice, and hence has $a\asymp Q^{n/2}$ along those levels. Simplicity of the fourth root gives $v_p(a^4+b^4)=2n\ell$ and $v_p(h)=n\ell$.

For these fixed local data the exponent pair tends to $(2\theta,1-\theta)$, where $\theta=k\log(11)/\log Q$. Now choose $p_j$ successively outside every previously obtained $h_i$, and choose $k_j,\ell_j$ with $\theta_j>1-\delta/2$ tending to $1-\delta/2$. Impose $a\equiv b\equiv1$ at the odd primes dividing the earlier $h_i$. This keeps the new quartic a unit there. At each stage arbitrarily large good lattice levels are available, so take $n_j$ large enough to absorb the local constants and satisfy the stated lower depth bound. This proves the assertions including pairwise coprimality. On this construction $11^{e_j}/a_j^2=a_j^{-\delta+o(1)}$. It gives no violation at the constant-factor endpoint.

For a finite control, at $p=17$ and $k=\ell=1$, the pair $(27941,13877)$ has exact local depths 2 and 4, with $a^2<78\cdot11^2\,17^4$ and full square part $h=17^2$. The pair $(160987,60523)$ gives the same depths at 11 and 41 with $h=41^2$. [Exact quartic factors and local checks](../scripts/prescribed_first_hits.gp)

## What holds for almost every target

For each fixed $D$, the set of targets $\xi\in\mathbf Z_{11}$ satisfying $|a/b-\xi|_{11}\le C a^{-2}$ for infinitely many primitive slopes of that kernel has Hausdorff dimension zero for each fixed $C>0$. If $\rho_D$ is the rank of $E_D(\mathbf Q)$, its Mordell–Weil lattice contains $O_D((\log(2H))^{\rho_D/2})$ points of canonical height at most $\log H+O(1)$. In the shell $2^j\le a<2^{j+1}$ these give $O_D((1+j)^{\rho_D/2})$ balls of radius at most $C 2^{-2j}$. Their diameters to any fixed positive power have finite sum over $j$. The countable union of these fixed-kernel limsup sets also has dimension zero. [Height and lattice count](20-counting-moving-primes.md)

For all admissible pairs of heights $X\le a\le2X$ and any $Y\ge1$,

$$
\#\{(a,b):h_1\ge Y\}\ll_\eta
 X^\eta\bigl(X^2/Y+X^{4/3}\bigr).
$$

To prove this, fix $h_1=h$ in a dyadic range $B\le h<2B$. The numerator $a$ is prime to $h$, and $b/a$ lies in one of at most $4^{\omega(h)}$ residue classes modulo $h^2$. This follows by simple-root lifting of $t^4+1$ at each odd prime of $h$. Two distinct primitive slopes in the same class have nonzero determinant divisible by $h^2$, hence spacing at least $h^2/(4X^2)$ in the interval $(0,1)$. Summing over $h$ gives $O_\eta(X^\eta(B+X^2/B))$, since $h\ll X^2$ and $4^{\omega(h)}\ll_\eta X^\eta$ after rescaling $\eta$. For $B>X^{4/3}$, use $D\ll X^4/B^2$. Each squarefree $D$ gives $O_\eta(X^\eta)$ pairs uniformly in $D$. Summing the two bounds over their dyadic ranges proves the claim. [Uniform count for each squarefree kernel](20-counting-moving-primes.md)

This gives a metric form of the remaining height estimate. Fix $\delta,C>0$. In the $11$-adic integers, let $E_{\delta,C}$ be the set of slopes $\xi$ for which infinitely many admissible pairs, with $11\nmid b$, satisfy

$$ |a/b-\xi|_{11}\le C a^{-2},\qquad h_1\ge a^\delta.$$

For $0<\delta<2$, its Hausdorff dimension for the metric $|\,\cdot\,|_{11}$ is at most
$$\min\!\left(\max(1-\delta/2,\,2/3),\ 2-\delta\right).$$
Indeed the shell bound above gives $O_\eta(X^{\eta+\max(2-\delta,\,4/3)})$ balls of radius at most $CX^{-2}$. Counting just the kernels $D\ll X^{4-2\delta}$ gives the other bound, $O_\eta(X^{4-2\delta+\eta})$ balls. The sum of the $s$th powers of the diameters converges over dyadic shells whenever $s$ exceeds the displayed minimum, upon choosing $\eta$ small. For $\delta\ge2$ the set is empty since $a>b$ and $D\ge2$ imply $h_1<a^2$. In particular for Haar-almost every $\xi$, every such sequence of approximants satisfies $h_1=a^{o(1)}$, even with all prime factors moving. Use the countable union over positive rational $\delta$ and positive integral $C$.

For the specified algebraic $\beta$, an individual conclusion is that $D\to\infty$ on every unbounded sequence of these approximants. Otherwise infinitely many would lie on a fixed genus-one curve $D v^2=u^4+1$. Apply fixed-place elliptic approximation to the preimages of $\beta$ under $u$ after a finite extension. Away from equality this gives $-\log|a/b-\beta|_{11}=o_D(\log a)$ along that curve, contradicting $|a/b-\beta|_{11}\ll a^{-2}$. In particular $h_1=o(a^2)$. For this specific $\beta$, the stronger $h_1=a^{o(1)}$ with all primes moving follows from [Note 00](00-effective-abc.md) and the transfer above. [Fixed-place elliptic approximation](22-primes-of-the-quartic-square-factor.md)
